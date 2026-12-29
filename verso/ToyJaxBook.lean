import ToyJaxBook.Preface
import ToyJaxBook.Ch00
import ToyJaxBook.Part1Intro
import ToyJaxBook.Ch01
import ToyJaxBook.Ch02
import ToyJaxBook.Ch03
import ToyJaxBook.Ch04
import ToyJaxBook.Ch05
import ToyJaxBook.Part2Intro
import ToyJaxBook.Ch06
import ToyJaxBook.Ch07
import ToyJaxBook.Part3Intro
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

An array compiler rewrites a tensor program several times before a single matrix entry is read — cancelling algebraic pairs, inferring shapes, lowering expression trees to flat instruction lists — and one unsound pass can silently alter numerical outputs or erase a shape-mismatch error. This book builds a complete verified compiler pipeline for matrix expressions in Lean 4, from total and error-aware semantics through a normalizing optimizer, a stack-machine code generator, static shape safety, and forward/backward small-step simulation.

{include 1 ToyJaxBook.Preface}

{include 1 ToyJaxBook.Ch00}

{include 1 ToyJaxBook.Part1Intro}

{include 1 ToyJaxBook.Ch01}

{include 1 ToyJaxBook.Ch02}

{include 1 ToyJaxBook.Ch03}

{include 1 ToyJaxBook.Ch04}

{include 1 ToyJaxBook.Ch05}

{include 1 ToyJaxBook.Part2Intro}

{include 1 ToyJaxBook.Ch06}

{include 1 ToyJaxBook.Ch07}

{include 1 ToyJaxBook.Part3Intro}

{include 1 ToyJaxBook.Ch08}

{include 1 ToyJaxBook.Ch09}

{include 1 ToyJaxBook.Ch10}

{include 1 ToyJaxBook.Glossary}

{include 1 ToyJaxBook.Licenses}
