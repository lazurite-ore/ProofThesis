open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Product using (_×_)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)

open import Common

open import Label.SecurityLattice


module GradualReference.Surface.Syntax {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Type.Type

private
  variable
    n : ℕ

data STerm : ℕ → Set where
  stm-unit : Label → STerm n
  stm-bool : 𝔹 → Label → STerm n
  stm-lam : GLabel → Type → STerm (suc n) → Label → BlameLabel → STerm n
  stm-var : Var n → STerm n
  stm-app : STerm n → STerm n → BlameLabel → STerm n
  stm-binary : STerm n → Op → STerm n → STerm n
  stm-if : STerm n → STerm n → STerm n → BlameLabel → STerm n
  stm-ref : STerm n → BlameLabel → STerm n
  stm-deref : STerm n → STerm n
  stm-assign : STerm n → STerm n → BlameLabel → STerm n
  stm-anno : STerm n → Type → BlameLabel → STerm n
  stm-let : STerm n → STerm (suc n) → STerm n
