open import Data.Nat using (ℕ; suc; _+_)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Product using (_×_)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)

open import Common
open import Label.SecurityLattice


module GradualReference.CastCalculus.Syntax {{𝓛 : Lattice}} where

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
  r-ptr : Addr → GLabel → Coercion → Coercion → RawValue n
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

-- size : Term n → ℕ

-- sizeⱽ : Value n → ℕ

-- sizeᴿ : RawValue n → ℕ


-- sizeᴿ r-unit = 1
-- sizeᴿ (r-bool _) = 1
-- sizeᴿ (r-ptr _ _ _ _) = 1
-- sizeᴿ (r-lam _ _ t _ _) = 1 + size t

-- sizeⱽ (r of _) = sizeᴿ r

-- size (tm-var _) = 1
-- size (tm-val v) = sizeⱽ v
-- size (tm-app t s) = 1 + size t + size s
-- size (tm-binary t _ s) = 1 + size t + size s
-- size (tm-if t s₁ s₂) = 1 + size t + size s₁ + size s₂
-- size (tm-ref _ t _) = 1 + size t
-- size (tm-deref t) = 1 + size t
-- size (tm-assign t s _) = 1 + size t + size s
-- size (tm-cast t _) = 1 + size t
-- size (tm-let t s) = 1 + size t + size s

-- data EvalContext : ℕ → Set where
--   f-app-r : Term n → EvalContext n
--   f-app-l : Value n → EvalContext n
--   f-binary-r : Op → Term n → EvalContext n
--   f-binary-l : Value n → Op → EvalContext n
--   f-if : Term n → Term n → EvalContext n
--   f-ref : Type → Addr → BlameLabel → EvalContext n
--   f-deref : EvalContext n
--   f-assign-r : Term n → BlameLabel → EvalContext n
--   f-assign-l : Value n → BlameLabel → EvalContext n
--   f-cast : Coercion → EvalContext n
--   f-let : Term (suc n) → EvalContext n

-- plug : EvalContext n → Term n → Term n
-- plug (f-app-r s) t = tm-app t s
-- plug (f-app-l v) t = tm-app (tm-val v) t
-- plug (f-binary-r op s) t = tm-binary t op s
-- plug (f-binary-l v op) t = tm-binary (tm-val v) op t
-- plug (f-if s₁ s₂) t = tm-if t s₁ s₂
-- plug (f-ref T o P) t = tm-ref T o t P
-- plug f-deref t = tm-deref t
-- plug (f-assign-r s P) t = tm-assign t s P
-- plug (f-assign-l v P) t = tm-assign (tm-val v) t P
-- plug (f-cast 𝐜) t = tm-cast t 𝐜
-- plug (f-let s) t = tm-let t s

joinVP : Value n → PLabel → Value n
joinVP (r of p') p = r of (p' ⊔ p)
