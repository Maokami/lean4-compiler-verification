import ToyJaxBook.Preface
import ToyJaxBook.Ch00
import ToyJaxBook.Ch01
import ToyJaxBook.Ch02
import ToyJaxBook.Ch03
import ToyJaxBook.Ch04
import ToyJaxBook.Ch05
import ToyJaxBook.Ch06
import ToyJaxBook.Ch07
import ToyJaxBook.Ch08
import ToyJaxBook.Ch09
import ToyJaxBook.Ch10
import ToyJaxBook.Glossary
import ToyJaxBook.Licenses

open Verso.Genre Manual

#doc (Manual) "Lean 4 and Compiler Verification" =>
%%%
authors := ["Jaeho Choi"]
shortTitle := "Lean 4 and Compiler Verification"
tag := "toy-jax"
%%%

An array compiler rewrites a program several times before the program runs, and a single wrong rewrite can change the numbers in the result without any error message. This book builds a small compiler for matrix expressions and proves, with proofs that Lean 4 checks, that its rewrites and its translation keep every result.

{include 1 ToyJaxBook.Preface}

{include 1 ToyJaxBook.Ch00}

{include 1 ToyJaxBook.Ch01}

{include 1 ToyJaxBook.Ch02}

{include 1 ToyJaxBook.Ch03}

{include 1 ToyJaxBook.Ch04}

{include 1 ToyJaxBook.Ch05}

{include 1 ToyJaxBook.Ch06}

{include 1 ToyJaxBook.Ch07}

{include 1 ToyJaxBook.Ch08}

{include 1 ToyJaxBook.Ch09}

{include 1 ToyJaxBook.Ch10}

{include 1 ToyJaxBook.Glossary}

{include 1 ToyJaxBook.Licenses}
