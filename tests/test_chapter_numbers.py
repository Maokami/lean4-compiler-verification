import unittest

import chapter_numbers as harness

SAMPLE = r"""
%%%
tag := "ch01-s2"
%%%

행렬은 $`A[0,0]=3·0+0−2=−2`이고 `view A`는 \[−2, −1, 0\]을 낸다. _강조_ 와 \_밑줄\_, [링크](https://x.y).

:::table +header
*
  * $`τ(A)`의 좌표
  * 값
*
  * (0,1)
  * $`A[1,0]`
:::

```lean (name := first)
#eval 1
```

```leanOutput first
1
```

```leanOutput second
2
```
"""


class NormalizeTest(unittest.TestCase):
    def test_prose_math_and_escapes(self):
        text = harness.normalize(SAMPLE)
        self.assertIn("$A[0,0]=3·0+0−2=−2$이고 view A는 [−2, −1, 0]을 낸다.", text)
        self.assertIn("강조 와 _밑줄_, 링크.", text)
        self.assertNotIn("`", text)

    def test_table_rows_become_lines(self):
        self.assertIn("$τ(A)$의 좌표 | 값\n(0,1) | $A[1,0]$\n", harness.normalize(SAMPLE))

    def test_code_is_dropped_and_outputs_are_grouped(self):
        text = harness.normalize(SAMPLE)
        self.assertNotIn("#eval", text)
        self.assertIn('<pre class="out"><code>1\n2</code></pre>', text)

    def test_every_chapter_has_a_module(self):
        for number in harness.CHAPTERS:
            self.assertTrue(callable(harness.load(number).numbers))


if __name__ == "__main__":
    unittest.main()
