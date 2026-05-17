open import Data.Nat using (ℕ; suc; _+_)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Product using (_×_)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)

open import Common
open import Label.SecurityLattice


module CastCalculus.Syntax {{𝓛 : Lattice}} where

open import Label.PLabel
open import Type.Type
open import Coercion.CLabel
open import Coercion.Coercion

private
  variable
    n : ℕ

data Error : Set where
  err-nsu-error : BlameLabel → Error
  err-blame : BlameLabel → Error

data Term : ℕ → Set

data RawValue : ℕ → Set where
  r-unit : RawValue n
  r-bool : 𝔹 → RawValue n
  r-ptr : Addr → Label → Coercion → Coercion → RawValue n
  r-lam : CLabel → Type → Term (suc n) → Coercion → Coercion → RawValue n
  
data Value : ℕ → Set where
  _of_ : RawValue n → PLabel → Value n

data Term where
  tm-var : Var n → Term n
  tm-val : Value n → Term n
  tm-app : Term n → Term n → Term n
  tm-binary : Term n → Op → Term n → Term n
  tm-if : Term n → Term n → Term n → Term n
  tm-ref : Type → Term n → BlameLabel → Term n
  tm-deref : Term n → Term n
  tm-assign : Term n → Term n → BlameLabel → Term n
  tm-cast : Term n → Coercion → Term n
  tm-let : Term n → Term (suc n) → Term n
  -- tm-error : Error → Term n
  -- tm-cast-pc : CLabel → Term n → Term n
  -- tm-prot : PLabel → Term n → Term n

joinVP : Value n → PLabel → Value n
joinVP (r of p') p = r of (p' ⊔ p)
