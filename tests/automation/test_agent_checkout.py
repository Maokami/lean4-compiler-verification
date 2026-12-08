"""The agent job of every gh-aw workflow sees the repository it reviews or edits.

gh-aw drops its default checkout of the repository (and of the PR branch) from the
agent job when the frontmatter steps contain actions/checkout. The capacity gate once
did that with a sparse checkout of scripts/ (.textbook-gate), and Continuous chapter
review then had no manuscript (run 47998875212). These checks read the compiled locks.
"""
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS = ROOT / '.github/workflows'
# Workflows whose agent reads or edits the checkout; the triage reads only the GitHub API.
NEEDS_CHECKOUT = ('chapter-review', 'korean-translation', 'pr-revision', 'reader-feedback')
GATED = NEEDS_CHECKOUT + ('maintenance-triage',)


def agent_steps(workflow):
    """The agent job's steps as (name, text) in order."""
    lock = (WORKFLOWS / f'{workflow}.lock.yml').read_text()
    job = re.search(r'^  agent:\n(.*?)(?=^  [a-z_]+:\n)', lock, re.S | re.M)[1]
    body = job[job.index('    steps:\n'):]
    steps = re.split(r'^      - ', body, flags=re.M)[1:]
    return [(re.search(r'name: (.+)', step)[1].strip() if 'name: ' in step else '', step) for step in steps]


def frontmatter(workflow):
    return (WORKFLOWS / f'{workflow}.md').read_text().split('\n---', 1)[0]


def agent_custom_steps(workflow):
    """The top-level steps: block, which gh-aw places in the agent job (on.steps is pre-activation)."""
    return re.search(r'^steps:\n((?:(?:  |#).*\n)*)', frontmatter(workflow) + '\n', re.M)[1]


class AgentCheckoutTests(unittest.TestCase):
    def test_custom_steps_never_check_out(self):
        for workflow in GATED:
            with self.subTest(workflow=workflow):
                steps = agent_custom_steps(workflow)
                self.assertIn('Gate this attempt on the daily AI run cap', steps)
                self.assertNotIn('uses: actions/checkout', steps)

    def test_agent_job_checks_out_the_repository_before_the_gate(self):
        for workflow in NEEDS_CHECKOUT:
            with self.subTest(workflow=workflow):
                steps = agent_steps(workflow)
                names = [name for name, _ in steps]
                self.assertIn('Checkout repository (gh-aw default)', names)
                checkout = dict(steps)['Checkout repository (gh-aw default)']
                # The whole repository at the workspace root, not a sparse side directory.
                self.assertNotRegex(checkout, r'\n\s+(path|sparse-checkout):')
                self.assertLess(names.index('Checkout repository (gh-aw default)'),
                                names.index('Execute Claude Code CLI'))
                self.assertLess(names.index('Checkout repository (gh-aw default)'),
                                names.index('Gate this attempt on the daily AI run cap'))
                # A /revise or PR-event run also needs the PR head.
                self.assertIn('Checkout PR branch', names)

    def test_gate_runs_main_code_outside_the_checkout(self):
        for workflow in GATED:
            with self.subTest(workflow=workflow):
                # The shell text as written in the gh-aw source; the lock quotes it.
                source = agent_custom_steps(workflow)
                self.assertIn('gate="$RUNNER_TEMP/textbook-gate/scripts"', source)
                self.assertIn('for name in review_capacity.py automation_common.py; do', source)
                self.assertIn('"repos/$GITHUB_REPOSITORY/contents/scripts/$name?ref=main" > "$gate/$name"', source)
                self.assertIn(f'run: python3 "$RUNNER_TEMP/textbook-gate/scripts/review_capacity.py" {workflow} --gate',
                              source)
                steps = agent_steps(workflow)
                names = [name for name, _ in steps]
                fetch, gate = (names.index('Fetch the capacity gate from main'),
                               names.index('Gate this attempt on the daily AI run cap'))
                self.assertEqual(gate, fetch + 1)
                self.assertIn('contents/scripts/$name?ref=main', steps[fetch][1])
                self.assertIn(f'run: python3 "$RUNNER_TEMP/textbook-gate/scripts/review_capacity.py" {workflow} --gate',
                              steps[gate][1])
                self.assertNotIn('.textbook-gate', (WORKFLOWS / f'{workflow}.lock.yml').read_text())

    def test_triage_keeps_no_checkout(self):
        self.assertIn('\ncheckout: false\n', frontmatter('maintenance-triage'))
        names = [name for name, _ in agent_steps('maintenance-triage')]
        self.assertNotIn('Checkout repository (gh-aw default)', names)


if __name__ == '__main__':
    unittest.main()
