import ToyJaxBook.Ch01
import ToyJaxBook.Ch02
import ToyJaxBook.Ch03
import ToyJaxBook.Ch04
import ToyJaxBook.Ch05
import ToyJaxBook.Ch06
import ToyJaxBook.Glossary
import ToyJaxBook.Licenses

open Verso.Genre Manual

#doc (Manual) "Lean 4 and Compiler Verification" =>
%%%
authors := ["Toy JAX textbook maintainers"]
shortTitle := "Lean 4 and Compiler Verification"
tag := "toy-jax"
%%%

When two matrices are added in a small tensor language, does the program that comes out of an optimizer and a compiler still produce the same value, or the same error, as the original expression? In this book you answer that question with proofs that Lean 4 checks.

Over six chapters you build Toy JAX, a small tensor language. You define what its expressions mean, write an optimization that removes double transposes, compile expressions to instructions for a stack machine and prove that the compiled code preserves both values and shape errors. Lean checks every definition, example, expected output and proof in the text when the book is built.

*How to read this book.* Each chapter places its exercises right after the idea they practice. Hints are folded under each exercise and the solutions are collected at the end of the chapter. Download the [practice files](practice/index.html) to run the starter files and the checker on your own computer. The [glossary](glossary/index.html) gives the Korean equivalents of the technical terms.

We begin in [Chapter 1](chapter-01/index.html) by running a first Lean file and proving facts about transposing a matrix.

{include 1 ToyJaxBook.Ch01}

{include 1 ToyJaxBook.Ch02}

{include 1 ToyJaxBook.Ch03}

{include 1 ToyJaxBook.Ch04}

{include 1 ToyJaxBook.Ch05}

{include 1 ToyJaxBook.Ch06}

{include 1 ToyJaxBook.Glossary}

{include 1 ToyJaxBook.Licenses}
