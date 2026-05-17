open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Fin using (Fin; zero; suc)
open import Data.Vec using (Vec; []; _∷_; lookup; updateAt; _[_]≔_; _[_]=_; map; zip)
open import Data.Vec.Relation.Unary.All using (All) renaming ([] to []All; _∷_ to _∷All_)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic renaming (⊤ to True)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; ¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; inspect; [_]; module ≡-Reasoning)
open import Function using (case_of_)

open import Depends

module PartialSemantic {{ 𝓓 : Depends }} where

open import ClosedElement
open import OpenElement
open import PartialElement


infix 5 _⨾_

_⨾_ : PPair → PPair → Maybe PPair
(r₁ , p₁) ⨾ (r₂ , p₂) with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
... | no _ = nothing
... | yes _ = just (⌊ r₂ ⌋ ⊓ r₁ , ⌊ p₁ ⌋ ⊔ p₂)

infix 4 ⊢_⦂_
-- infix 4 ⊢ʳ_⦂_

data ⊢_⦂_ : PartialElement → OpenElement → Set where
  ⊢⊤ : ⊢ ⊤ᵖ ⦂ ⊤ᵒ
  ⊢⊥ : ⊢ ⊥ᵖ ⦂ ⊥ᵒ
  ⊢prim : ∀ {x} → ⊢ primᵖ x ⦂ primᵒ x
  ⊢ctor
    : ∀ {f : Constructor} {ps : Vec PartialElement (arity f)} {es : Vec OpenElement (arity f)}
    → All (λ {(p , e) → ⊢ p ⦂ e}) (zip ps es)
    -----------------------------------------------
    → ⊢ ctorᵖ f ps ⦂ ctorᵒ f es
  ⊢?
    : ∀ ℓ
    ----------------------
    → ⊢ ℓ ？ ⦂ ⋆

-- data ⊢ʳ_⦂_ : RawElement → OpenElement → Set where
--   ⊢⊤ : ⊢ʳ ⊤ᵖ ⦂ ⊤ᵒ
--   ⊢⊥ : ⊢ʳ ⊥ᵖ ⦂ ⊥ᵒ
--   ⊢prim : ∀ {x} → ⊢ʳ primᵖ x ⦂ primᵒ x
--   ⊢ctor
--     : ∀ {f : Constructor} {ps : Vec PartialElement (arity f)} {es : Vec OpenElement (arity f)}
--     → All (λ {(p , e) → ⊢ p ⦂ e}) (zip ps es)
--     -----------------------------------------------
--     → ⊢ʳ ctorᵖ f ps ⦂ ctorᵒ f es

-- data ⊢_⦂_ where
--   ⊢!
--     : ∀ {r o}
--     → ⊢ʳ r ⦂ o
--     ----------------------
--     → ⊢ r ！ ⦂ o
--   ⊢?
--     : ∀ r
--     ----------------------
--     → ⊢ r ？ ⦂ ⋆



data Coercion : Set where
  ⟨_⇒_⟩ : OpenElement → OpenElement → Coercion

infix 4 ⊢ᴾ_⦂_

data ⊢ᴾ_⦂_ : PPair → Coercion → Set where
  ⊢Pc
    : ∀ {r p o₁ o₂}
    → ⊢ r ⦂ o₁
    → ⊢ p ⦂ o₂
    → ⌊ r ⌋ ≼ ⌊ p ⌋
    -----------------------------
    → ⊢ᴾ (r , p) ⦂ ⟨ o₁ ⇒ o₂ ⟩
  ⊢P?
    -----------------------------
    : ⊢ᴾ (⊤ ？ , ⊥ ？) ⦂ ⟨ ⋆ ⇒ ⋆ ⟩

relation-pres
  : ∀ {r₁ p₁ r₂ p₂ r p}
  → (r₁ , p₁) ⨾ (r₂ , p₂) ≡ just (r , p)
  -------------------------------------------------------------------
  → ⌊ r ⌋ ≼ ⌊ r₁ ⌋ × ⌊ r ⌋ ≼ ⌊ r₂ ⌋ × ⌊ p₁ ⌋ ≼ ⌊ p ⌋ × ⌊ p₂ ⌋ ≼ ⌊ p ⌋
relation-pres {r₁} {p₁} {r₂} {p₂} {r} {p} eq with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
relation-pres {r₁} {p₁} {r₂} {p₂} {r} {p} () | no _
relation-pres {r₁} {p₁} {r₂} {p₂} {r} {p} refl | yes _
  rewrite ⌊⌋-⊓ ⌊ r₂ ⌋ r₁ | ⌊⌋-⊔ ⌊ p₁ ⌋ p₂
  = ⋏-≼-right ⌊ r₂ ⌋ ⌊ r₁ ⌋ , ⋏-≼-left ⌊ r₂ ⌋ ⌊ r₁ ⌋ , ⋎-≼-left ⌊ p₁ ⌋ ⌊ p₂ ⌋ , ⋎-≼-right ⌊ p₁ ⌋ ⌊ p₂ ⌋
  

merge-lemma-1
  : ∀ ℓ {p g}
  → ⊢ p ⦂ g
  → ℓ ≼ ⌊ p ⌋
  ------------------------
  → ⊢ ℓ ⊔ p ⦂ g

merge-lemma-2
  : ∀ ℓ {r g}
  → ⊢ r ⦂ g
  → ⌊ r ⌋ ≼ ℓ
  ------------------------
  → ⊢ ℓ ⊓ r ⦂ g

merge-lemma-1-vec
  : ∀ {n} {vars : Vec Variance n} {ps₁} {ps₂ : Vec PartialElement n} {es : Vec OpenElement n}
  → All (λ {(p , e) → ⊢ p ⦂ e}) (zip ps₂ es)
  → AllVariance vars ps₁ (map ⌊_⌋ ps₂)
  → All (λ { (p , e) → ⊢ p ⦂ e }) (zip (⊔-vec vars ps₁ ps₂) es)
merge-lemma-1-vec {vars = []} {[]} {[]} {[]} []All nil = []All
merge-lemma-1-vec {vars = Covariant ∷ vars} {p₁ ∷ ps₁} {p₂ ∷ ps₂} {e ∷ es} 
                  (p₂⦂e ∷All all) (cons app apps)
  = merge-lemma-1 p₁ p₂⦂e app ∷All merge-lemma-1-vec all apps
merge-lemma-1-vec {vars = Contravariant ∷ vars} {p₁ ∷ ps₁} {p₂ ∷ ps₂} {e ∷ es} 
                  (p₂⦂e ∷All all) (cons app apps) 
  = merge-lemma-2 p₁ p₂⦂e app ∷All merge-lemma-1-vec all apps


merge-lemma-2-vec
  : ∀ {n} {vars : Vec Variance n} {ps₁ : Vec PartialElement n} {ps₂} {es : Vec OpenElement n}
  → All (λ {(p , e) → ⊢ p ⦂ e}) (zip ps₁ es)
  → AllVariance vars (map ⌊_⌋ ps₁) ps₂
  → All (λ { (p , e) → ⊢ p ⦂ e }) (zip (⊓-vec vars ps₂ ps₁) es)
merge-lemma-2-vec {vars = []} {[]} {[]} {[]} []All nil = []All
merge-lemma-2-vec {vars = Covariant ∷ vars} {p₁ ∷ ps₁} {p₂ ∷ ps₂} {e ∷ es} 
                  (p₂⦂e ∷All all) (cons app apps)
  = merge-lemma-2 p₂ p₂⦂e app ∷All merge-lemma-2-vec all apps
merge-lemma-2-vec {vars = Contravariant ∷ vars} {p₁ ∷ ps₁} {p₂ ∷ ps₂} {e ∷ es} 
                  (p₂⦂e ∷All all) (cons app apps) 
  = merge-lemma-1 p₂ p₂⦂e app ∷All merge-lemma-2-vec all apps

merge-lemma-1 ⊤ ⊢⊤ ≼₁ = ⊢⊤
merge-lemma-1 ⊤ (⊢? ℓ) ≼₁ = ⊢? _
merge-lemma-1 ⊥ {p₂} ⊢p₂ ≼₁ rewrite ⊥-⊔-ident-l p₂ = ⊢p₂
merge-lemma-1 (prim x) ⊢⊤ ≼₁ = ⊢⊤
merge-lemma-1 (prim x) (⊢prim {y}) (≼-prim ≤₁) rewrite ∨-≤ x y ≤₁ = ⊢prim
merge-lemma-1 (prim x) (⊢? ℓ) ≼₁ = ⊢? _
merge-lemma-1 (ctor f x) ⊢⊤ ≼₁ = ⊢⊤
merge-lemma-1 (ctor f xs) (⊢ctor {.f} {ys} x) (≼-ctor x₁) with f ≟-ctor f
... | yes refl rewrite ⌊⌋-vec→map ys = ⊢ctor (merge-lemma-1-vec x x₁)
... | no neq = ⊥-elim (neq refl)
merge-lemma-1 (ctor f x) (⊢? ℓ) ≼₁ = ⊢? _

merge-lemma-2 ⊤ {r} ⊢p ≼₁ rewrite ⊤-⊓-ident-l r = ⊢p
merge-lemma-2 ⊥ ⊢⊥ ≼₁ = ⊢⊥
merge-lemma-2 ⊥ (⊢? ℓ) ≼₁ = ⊢? _
merge-lemma-2 (prim x) ⊢⊥ ≼₁ = ⊢⊥
merge-lemma-2 (prim x) (⊢prim {y}) (≼-prim ≤₁) rewrite ∧-≤ y x ≤₁ = ⊢prim
merge-lemma-2 (prim x) (⊢? ℓ) ≼₁ = ⊢? _
merge-lemma-2 (ctor f x) ⊢⊥ ≼₁ = ⊢⊥
merge-lemma-2 (ctor f xs) (⊢ctor {.f} {ys} x) (≼-ctor x₁) with f ≟-ctor f
... | yes refl rewrite ⌊⌋-vec→map ys = ⊢ctor (merge-lemma-2-vec x x₁)
... | no ne = ⊥-elim (ne refl)
merge-lemma-2 (ctor f x) (⊢? ℓ) ≼₁ = ⊢? _

-- merge-lemma-1 ⊢⊤ ⊢⊤ ≼₁ = ⊢⊤
-- merge-lemma-1 ⊢⊤ (⊢? ℓ) ≼₁ = ⊢? _
-- merge-lemma-1 {p₁} {p₂} ⊢⊥ ⊢p₂ ≼₁ rewrite ⊥-⊔-ident-l p₂ = ⊢p₂
-- merge-lemma-1 ⊢prim ⊢⊤ ≼₁ = ⊢⊤
-- merge-lemma-1 (⊢prim {x}) (⊢prim {y}) (≼-prim ≤₁) rewrite ∨-≤ x y ≤₁ = ⊢prim
-- merge-lemma-1 ⊢prim (⊢? ℓ) ≼₁ = ⊢? _
-- merge-lemma-1 (⊢ctor x) ⊢⊤ ≼₁ = ⊢⊤
-- merge-lemma-1 (⊢ctor {f} {xs} x) (⊢ctor {.f} {ys} x₁) (≼-ctor x₂) with f ≟-ctor f
-- ... | yes refl rewrite ⌊⌋-vec→map xs | ⌊⌋-vec→map ys = ⊢ctor (merge-lemma-1-vec x x₁ x₂)
-- ... | no ne = ⊥-elim (ne refl)
-- merge-lemma-1 (⊢ctor x) (⊢? ℓ) ≼₁ = ⊢? _
-- merge-lemma-1 (⊢? ℓ) ⊢⊤ ≼₁ = ⊢⊤
-- merge-lemma-1 (⊢? ⊥) ⊢⊥ ≼₁ = ⊢⊥
-- merge-lemma-1 (⊢? ⊥) ⊢prim ≼₁ = ⊢prim
-- merge-lemma-1 (⊢? (prim x)) (⊢prim {y}) (≼-prim ≤₁) rewrite ∨-≤ x y ≤₁ = ⊢prim
-- merge-lemma-1 (⊢? ⊥) (⊢ctor x) ≼₁ = ⊢ctor x
-- merge-lemma-1 (⊢? (ctor f xs)) (⊢ctor {.f} {ys} x₁) (≼-ctor x₂) with f ≟-ctor f
-- ... | yes refl = ⊢ctor {!   !}
-- ... | no ne = ⊥-elim (ne refl)
-- -- merge-lemma-1 (⊢ctor x) (⊢? ℓ) ≼₁ = ⊢? _
-- -- rewrite (⌊⌋-vec→map ps₁) | (⌊⌋-vec→map ps₂)
-- --   = ⊢! (⊢ctor (merge-lemma-1-vec x x₁ x₂))
-- merge-lemma-1 (⊢? ℓ) (⊢? ℓ₁) ≼₁ = ⊢? _

-- typing-raw-element : ∀ r → ∃[ o ] ⊢ʳ r ⦂ o

-- typing-partial-element : ∀ p → ∃[ o ] ⊢ p ⦂ o
-- typing-partial-element (x ？) = _ , ⊢? x
-- typing-partial-element (x ！) using _ , ⊢x ← typing-raw-element x = _ , ⊢! ⊢x

-- typing-vec : ∀ {n} (ps : Vec _ n) → ∃[ es ] All (λ { (p , e) → ⊢ p ⦂ e }) (zip ps es)
-- typing-vec [] = [] , []All
-- typing-vec (p ∷ ps)
--   using _ , ⊢p ← typing-partial-element p
--   using _ , ⊢ps ← typing-vec ps
--   = _ , ⊢p ∷All ⊢ps

-- typing-raw-element ⊤ᵖ = _ , ⊢⊤
-- typing-raw-element ⊥ᵖ = _ , ⊢⊥
-- typing-raw-element (primᵖ x) = _ , ⊢prim
-- typing-raw-element (ctorᵖ f x) 
--   = let _ , x₁ = typing-vec x in _ , ⊢ctor x₁


-- merge-lemma-1-vec
--   : ∀ {n} {vars : Vec Variance n} {ps₁ ps₂ : Vec PartialElement n} {es₁ es₂ : Vec OpenElement n}
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip ps₁ es₁)
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip ps₂ es₂)
--   → AllVariance vars (map ⌊_⌋ ps₁) (map ⌊_⌋ ps₂)
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip (⊔-vec vars ps₁ ps₂) es₂)
-- merge-lemma-1-vec {vars = []} {[]} {[]} {[]} {[]} []All []All nil = []All
-- merge-lemma-1-vec {vars = Covariant ∷ vars} {p₁ ∷ ps₁} {p₂ ∷ ps₂} {e₁ ∷ es₁} {e₂ ∷ es₂} 
--                   (p₁⦂e₁ ∷All all₁) (p₂⦂e₂ ∷All all₂) (cons app apps) = 
--   merge-lemma-1 p₁⦂e₁ p₂⦂e₂ app ∷All merge-lemma-1-vec all₁ all₂ apps
-- merge-lemma-1-vec {vars = Contravariant ∷ vars} {p₁ ∷ ps₁} {p₂ ∷ ps₂} {e₁ ∷ es₁} {e₂ ∷ es₂} 
--                   (p₁⦂e₁ ∷All all₁) (p₂⦂e₂ ∷All all₂) (cons app apps) 
--   = merge-lemma-2 p₂⦂e₂ p₁⦂e₁ app ∷All merge-lemma-1-vec all₁ all₂ apps

-- merge-lemma-2-vec
--   : ∀ {n} {vars : Vec Variance n} {rs₁ rs₂ : Vec PartialElement n} {es₁ es₂ : Vec OpenElement n}
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip rs₁ es₁)
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip rs₂ es₂)
--   → AllVariance vars (map ⌊_⌋ rs₁) (map ⌊_⌋ rs₂)
--   → All (λ {(p , e) → ⊢ p ⦂ e}) (zip (⊓-vec vars rs₂ rs₁) es₁)
-- merge-lemma-2-vec {vars = []} {[]} {[]} {[]} {[]} []All []All nil = []All
-- merge-lemma-2-vec {vars = Covariant ∷ vars} {r₁ ∷ rs₁} {r₂ ∷ rs₂} {e₁ ∷ es₁} {e₂ ∷ es₂} 
--                   (r₁⦂e₁ ∷All all₁) (r₂⦂e₂ ∷All all₂) (cons app apps) = 
--   merge-lemma-2 r₁⦂e₁ r₂⦂e₂ app ∷All merge-lemma-2-vec all₁ all₂ apps
-- merge-lemma-2-vec {vars = Contravariant ∷ vars} {r₁ ∷ rs₁} {r₂ ∷ rs₂} {e₁ ∷ es₁} {e₂ ∷ es₂} 
--                   (r₁⦂e₁ ∷All all₁) (r₂⦂e₂ ∷All all₂) (cons app apps) = 
--   merge-lemma-1 r₂⦂e₂ r₁⦂e₁ app ∷All merge-lemma-2-vec all₁ all₂ apps

-- merge-lemma-1 (⊢! ⊢⊤) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢! ⊢⊥) (⊢! {r} x₁) ≼₁ rewrite ⊥-⊔ʳ-ident r = ⊢! x₁
-- merge-lemma-1 (⊢! ⊢prim) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢! ⊢prim) (⊢! ⊢prim) (≼-prim x)
--   rewrite ∨-≤ _ _ x
--   = ⊢! ⊢prim
-- merge-lemma-1 (⊢! (⊢ctor x)) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢! (⊢ctor {f} {ps₁} {es₁} x)) (⊢! (⊢ctor {_} {ps₂} {es₂} x₁)) (≼-ctor x₂) 
--   with f ≟-ctor f
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl
--   rewrite (⌊⌋-vec→map ps₁) | (⌊⌋-vec→map ps₂)
--   = ⊢! (⊢ctor (merge-lemma-1-vec x x₁ x₂))
-- merge-lemma-1 (⊢! x) (⊢? r) ≼₁ = ⊢? _
-- merge-lemma-1 (⊢? ⊤ᵖ) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢? ⊥ᵖ) (⊢! {r} x) ≼₁ rewrite ⊥-⊔ʳ-ident r = ⊢! x
-- merge-lemma-1 (⊢? (primᵖ x)) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢? (primᵖ x)) (⊢! ⊢prim) (≼-prim x₁)
--   rewrite ∨-≤ _ _ x₁
--   = ⊢! ⊢prim
-- merge-lemma-1 (⊢? (ctorᵖ f x)) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-1 (⊢? (ctorᵖ f ps₁)) (⊢! (⊢ctor {_} {ps₂} {es₂} x₁)) (≼-ctor x₂)
--   with f ≟-ctor f
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl 
--   using _ , ⊢ps₁ ← typing-vec ps₁
--   rewrite (⌊⌋-vec→map ps₁) | (⌊⌋-vec→map ps₂)
--   = ⊢! (⊢ctor (merge-lemma-1-vec ⊢ps₁ x₁ x₂))
-- merge-lemma-1 (⊢? r₁) (⊢? r₂) ≼₁ = ⊢? _

-- merge-lemma-2 (⊢! ⊢⊤) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-2 (⊢! ⊢⊥) (⊢! {r} x₁) ≼₁ rewrite ⊥-absorbs-⊓ʳ-1 r = ⊢! ⊢⊥
-- merge-lemma-2 (⊢! ⊢prim) (⊢! ⊢⊤) ≼₁ = ⊢! ⊢prim
-- merge-lemma-2 (⊢! ⊢prim) (⊢! ⊢prim) (≼-prim ≤₁)
--   rewrite ∧-≤ _ _ ≤₁
--   = ⊢! ⊢prim
-- merge-lemma-2 (⊢! (⊢ctor x)) (⊢! ⊢⊤) ≼₁ = ⊢! (⊢ctor x)
-- merge-lemma-2 (⊢! (⊢ctor {f} {ps₁} x)) (⊢! (⊢ctor {f} {ps₂} x₁)) (≼-ctor x₂)
--   with f ≟-ctor f
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl
--   rewrite (⌊⌋-vec→map ps₁) | (⌊⌋-vec→map ps₂)
--   = ⊢! (⊢ctor (merge-lemma-2-vec x x₁ x₂))
-- merge-lemma-2 (⊢! ⊢⊤) (⊢? ⊤ᵖ) ≼₁ = ⊢! ⊢⊤
-- merge-lemma-2 (⊢! ⊢⊥) (⊢? r) ≼₁ rewrite ⊥-absorbs-⊓ʳ-1 r = ⊢! ⊢⊥
-- merge-lemma-2 (⊢! ⊢prim) (⊢? ⊤ᵖ) ≼₁ = ⊢! ⊢prim
-- merge-lemma-2 (⊢! ⊢prim) (⊢? (primᵖ x)) (≼-prim ≤₁)
--   rewrite ∧-≤ _ _ ≤₁
--   = ⊢! ⊢prim
-- merge-lemma-2 (⊢! (⊢ctor x)) (⊢? ⊤ᵖ) ≼₁ = ⊢! (⊢ctor x)
-- merge-lemma-2 (⊢! (⊢ctor {f} {ps₁} x)) (⊢? (ctorᵖ f ps₂)) (≼-ctor x₂)
--   with f ≟-ctor f
-- ... | no ne = ⊥-elim (ne refl)
-- ... | yes refl
--   rewrite (⌊⌋-vec→map ps₁) | (⌊⌋-vec→map ps₂)
--   using _ , ⊢ps₂ ← typing-vec ps₂
--   = ⊢! (⊢ctor (merge-lemma-2-vec x ⊢ps₂ x₂))
-- merge-lemma-2 (⊢? r) (⊢! x) ≼₁ = ⊢? _
-- merge-lemma-2 (⊢? r) (⊢? r₁) ≼₁ = ⊢? _

merge-mono
  : ∀ {r₁ p₁ r₂ p₂ g₁ g₂ g₃}
  → ⊢ r₁ ⦂ g₁
  → ⊢ r₂ ⦂ g₂
  → ⌊ r₁ ⌋ ≼ ⌊ p₁ ⌋
  → ⊢ p₁ ⦂ g₂
  → ⊢ p₂ ⦂ g₃
  → ⌊ r₂ ⌋ ≼ ⌊ p₂ ⌋
  → ⌊ p₁ ⌋ ≼ ⌊ r₂ ⌋
  -------------------------------------------
  → ⊢ᴾ ⌊ r₂ ⌋ ⊓ r₁ , ⌊ p₁ ⌋ ⊔ p₂ ⦂ ⟨ g₁ ⇒ g₃ ⟩
merge-mono {r₁} {p₁} {r₂} {p₂} ⊢r₁ ⊢r₂ ≼₁ ⊢p₁ ⊢p₂ ≼₂ ≼₃
  = ⊢Pc (merge-lemma-2 ⌊ r₂ ⌋ ⊢r₁ (≼-trans ≼₁ ≼₃)) (merge-lemma-1 ⌊ p₁ ⌋ ⊢p₂ (≼-trans ≼₃ ≼₂)) k
  where
    k : ⌊ ⌊ r₂ ⌋ ⊓ r₁ ⌋ ≼ ⌊ ⌊ p₁ ⌋ ⊔ p₂ ⌋
    k rewrite (⌊⌋-⊓ ⌊ r₂ ⌋ r₁) | (⌊⌋-⊔ ⌊ p₁ ⌋ p₂)
      = ≼-trans (⋏-≼-right ⌊ r₂ ⌋ ⌊ r₁ ⌋) (≼-trans ≼₁ (⋎-≼-left ⌊ p₁ ⌋ ⌊ p₂ ⌋))

pres
  : ∀ {P₁ P₂ P g₁ g₂ g₃}
  → ⊢ᴾ P₁ ⦂ ⟨ g₁ ⇒ g₂ ⟩
  → ⊢ᴾ P₂ ⦂ ⟨ g₂ ⇒ g₃ ⟩
  → P₁ ⨾ P₂ ≡ just P
  -------------------------------------------
  → ⊢ᴾ P ⦂ ⟨ g₁ ⇒ g₃ ⟩
pres {r₁ , p₁} {r₂ , p₂} ⊢P₁ ⊢P₂ eq with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
pres {r₁ , p₁} {r₂ , p₂} ⊢P₁ ⊢P₂ () | no _
pres {r₁ , p₁} {r₂ , p₂} (⊢Pc x x₁ x₂) (⊢Pc x₃ x₄ x₅) refl | yes ≼₁ = merge-mono x x₃ x₂ x₁ x₄ x₅ ≼₁
pres {r₁ , p₁} {r₂ , p₂} (⊢Pc x x₁ x₂) ⊢P? refl | yes _ rewrite ⊤-⊓-ident-l r₁ | ⊥-⋎-ident ⌊ p₁ ⌋ = ⊢Pc x (⊢? _) x₂
pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc x x₁ x₂) refl | yes _ rewrite ⊥-⊔-ident-l p₂ | ⊤-⋏-ident ⌊ r₂ ⌋ = ⊢Pc (⊢? _) x₁ x₂
pres {r₁ , p₁} {r₂ , p₂} ⊢P? ⊢P? refl | yes _ = ⊢P?



-- pres {r₁ , p₁} {r₂ , p₂} ⊢P₁ ⊢P₂ eq with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P₁ ⊢P₂ () | no _
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc x x₁ x₂) (⊢Pc x₃ x₄ x₅) refl | yes ≼₁ = merge-mono x x₃ x₂ x₁ x₄ x₅ ≼₁
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? ⊢P? refl | yes _ = ⊢P?
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢! x) (⊢? ⊤ᵖ) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢! x) (⊢? (⊤ᵖ ⊔ʳ ⊥ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢! x) (⊢? ⊥ᵖ) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢! x) (⊢? (⊥ᵖ ⊔ʳ ⊥ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢! x) (⊢? (primᵖ x₁)) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢! x) (⊢? (primᵖ x₁ ⊔ʳ ⊥ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢! x) (⊢? (ctorᵖ f x₁)) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢! x) (⊢? (ctorᵖ f x₁ ⊔ʳ ⊥ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢? ℓ) (⊢? ⊤ᵖ) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ℓ)) (⊢? (⊤ᵖ ⊔ʳ ⊥ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢? ℓ) (⊢? ⊥ᵖ) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ℓ)) (⊢? (⊥ᵖ ⊔ʳ ⊥ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢? ℓ) (⊢? (primᵖ x)) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ℓ)) (⊢? (primᵖ x ⊔ʳ ⊥ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢? ℓ) (⊢? (ctorᵖ f x)) x₂) ⊢P? refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ℓ)) (⊢? (ctorᵖ f x ⊔ʳ ⊥ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊤ᵖ) (⊢! {r} ⊢⊥) x₂) refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ⊤ᵖ)) (⊢! ⊢⊥) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊤ᵖ) (⊢! {r} ⊢prim) x₂) refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ⊤ᵖ)) (⊢! ⊢prim) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊤ᵖ) (⊢! {r} (⊢ctor x)) x₂) refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ⊤ᵖ)) (⊢! (⊢ctor x)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢! {⊤ᵖ} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢! {⊥ᵖ} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢! {primᵖ x} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢! {ctorᵖ f x} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x)) (⊢! {⊤ᵖ} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x)) (⊢! {primᵖ x₃} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢! {⊤ᵖ} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢! {ctorᵖ f₁ x₃} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊤ᵖ) (⊢! {⊤ᵖ} x₁) x₂) refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ⊤ᵖ)) (⊢! x₁) x₂
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢! ⊢⊤) (⊢! ()) x₂) ⊢P? refl | yes _
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢! ⊢⊥) (⊢! ()) x₂) ⊢P? refl | yes _
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢! ⊢prim) (⊢! ()) x₂) ⊢P? refl | yes _
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢! (⊢ctor x)) (⊢! ()) x₂) ⊢P? refl | yes _
-- pres {r₁ , p₁} {r₂ , p₂} (⊢Pc (⊢? ℓ) (⊢! ()) x₂) ⊢P? refl | yes _
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x)) (⊢! ⊢⊥) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x ⊓ʳ ⊤ᵖ)) (⊢! ⊢⊥) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢! ⊢⊥) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢! ⊢⊥) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢! ⊢prim) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢! ⊢prim) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x₁)) (⊢! (⊢ctor x)) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x₁ ⊓ʳ ⊤ᵖ)) (⊢! (⊢ctor x)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊤ᵖ) (⊢? ⊤ᵖ) x₂) refl | yes _ = ⊢Pc (⊢? (⊤ᵖ ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ⊤ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢? ⊤ᵖ) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ⊤ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢? ⊥ᵖ) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ⊥ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢? (primᵖ x)) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ primᵖ x)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? ⊥ᵖ) (⊢? (ctorᵖ f x)) x₂) refl | yes _ = ⊢Pc (⊢? (⊥ᵖ ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ctorᵖ f x)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x)) (⊢? ⊤ᵖ) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ⊤ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (primᵖ x)) (⊢? (primᵖ x₁)) x₂) refl | yes _ = ⊢Pc (⊢? (primᵖ x ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ primᵖ x₁)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢? ⊤ᵖ) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ⊤ᵖ)) x₂
-- pres {r₁ , p₁} {r₂ , p₂} ⊢P? (⊢Pc (⊢? (ctorᵖ f x)) (⊢? (ctorᵖ f₁ x₁)) x₂) refl | yes _ = ⊢Pc (⊢? (ctorᵖ f x ⊓ʳ ⊤ᵖ)) (⊢? (⊥ᵖ ⊔ʳ ctorᵖ f₁ x₁)) x₂


_⨾⨾_ : Maybe PPair → Maybe PPair → Maybe PPair
nothing ⨾⨾ _ = nothing
_ ⨾⨾ nothing = nothing
just P₁ ⨾⨾ just P₂ = P₁ ⨾ P₂

⨾⨾-nothing : ∀ P → P ⨾⨾ nothing ≡ nothing
⨾⨾-nothing (just x) = refl
⨾⨾-nothing nothing = refl

⨾-com
  : ∀ P₁ P₂ P₃
  → (P₁ ⨾⨾ P₂) ⨾⨾ P₃ ≡ P₁ ⨾⨾ (P₂ ⨾⨾ P₃)
⨾-com (just (r₁ , p₁)) (just (r₂ , p₂)) (just (r₃ , p₃)) with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋ | ≼-dec ⌊ p₂ ⌋ ⌊ r₃ ⌋
⨾-com (just (r₁ , p₁)) (just (r₂ , p₂)) (just (r₃ , p₃)) | yes ≼₁ | yes ≼₂
  with ≼-dec ⌊ ⌊ p₁ ⌋ ⊔ p₂ ⌋ ⌊ r₃ ⌋ | ≼-dec ⌊ p₁ ⌋ ⌊ ⌊ r₃ ⌋ ⊓ r₂ ⌋
... | yes ≼₃ | yes ≼₄ = cong just (cong₂ _,_ (sym (⊓-assoc ⌊ r₃ ⌋ r₂ r₁)) (⊔-assoc ⌊ p₁ ⌋ p₂ p₃))
... | yes ≼₃ | no ⋠₄
  rewrite ⌊⌋-⊔ ⌊ p₁ ⌋ p₂ | ⌊⌋-⊓ ⌊ r₃ ⌋ r₂
  = ⊥-elim (⋠₄ (⋏-greatest-lower-bound (≼-trans (⋎-≼-left ⌊ p₁ ⌋ ⌊ p₂ ⌋) ≼₃) ≼₁))
... | no ⋠₃ | yes ≼₄
  rewrite ⌊⌋-⊔ ⌊ p₁ ⌋ p₂ | ⌊⌋-⊓ ⌊ r₃ ⌋ r₂
  = ⊥-elim (⋠₃ (⋎-least-upper-bound (≼-trans ≼₄ (⋏-≼-left ⌊ r₃ ⌋ ⌊ r₂ ⌋)) ≼₂))
... | no ⋠₃ | no ⋠₄ = refl
⨾-com (just (r₁ , p₁)) (just (r₂ , p₂)) (just (r₃ , p₃)) | yes ≼₁ | no ⋠₂
  with ≼-dec ⌊ ⌊ p₁ ⌋ ⊔ p₂ ⌋ ⌊ r₃ ⌋
... | yes ≼₃ rewrite ⌊⌋-⊔ ⌊ p₁ ⌋ p₂ = ⊥-elim (⋠₂ (≼-trans (⋎-≼-right ⌊ p₁ ⌋ ⌊ p₂ ⌋) ≼₃))
... | no _ = refl
⨾-com (just (r₁ , p₁)) (just (r₂ , p₂)) (just (r₃ , p₃)) | no ⋠₁ | yes ≼₂
  with ≼-dec ⌊ p₁ ⌋ ⌊ ⌊ r₃ ⌋ ⊓ r₂ ⌋
... | yes ≼₃ rewrite ⌊⌋-⊓ ⌊ r₃ ⌋ r₂ = ⊥-elim (⋠₁ (≼-trans ≼₃ (⋏-≼-right ⌊ r₃ ⌋ ⌊ r₂ ⌋)))
... | no _ = refl
⨾-com (just (r₁ , p₁)) (just (r₂ , p₂)) (just (r₃ , p₃)) | no _ | no _ = refl
⨾-com (just P₁) (just P₂) nothing = ⨾⨾-nothing (P₁ ⨾ P₂)
⨾-com (just x) nothing P₃ = refl
⨾-com nothing P₂ P₃ = refl

merge→≼
  : ∀ {r₁ r₂ p₁ p₂ P}
  → (r₁ , p₁) ⨾ (r₂ , p₂) ≡ just P
  ----------------------------------
  → ⌊ p₁ ⌋ ≼ ⌊ r₂ ⌋
merge→≼ {r₁} {r₂} {p₁} {p₂} {P} eq with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
merge→≼ {r₁} {r₂} {p₁} {p₂} {P} refl | yes ≼₁ = ≼₁
merge→≼ {r₁} {r₂} {p₁} {p₂} {P} () | no _

≼→merge
  : ∀ {r₁ r₂ p₁ p₂}
  → ⌊ p₁ ⌋ ≼ ⌊ r₂ ⌋
  -----------------------------------------
  → ∃[ P ] (r₁ , p₁) ⨾ (r₂ , p₂) ≡ just P
≼→merge {_} {r₂} {p₁} {_} ≼₁ with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
... | yes _ = _ , refl
... | no ⋠₁ = ⊥-elim (⋠₁ ≼₁)

merge-result
  : ∀ {r₁ r₂ p₁ p₂ r p}
  → (r₁ , p₁) ⨾ (r₂ , p₂) ≡ just (r , p)
  ------------------------------------------
  → r ≡ ⌊ r₂ ⌋ ⊓ r₁ × p ≡ ⌊ p₁ ⌋ ⊔ p₂
merge-result {r₁} {r₂} {p₁} {p₂} mg with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
merge-result {r₁} {r₂} {p₁} {p₂} refl | yes _ = refl , refl
merge-result {r₁} {r₂} {p₁} {p₂} () | no _

merge-fail→⋠
  : ∀ {r₁ r₂ p₁ p₂}
  → (r₁ , p₁) ⨾ (r₂ , p₂) ≡ nothing
  ----------------------------------
  → ⌊ p₁ ⌋ ⋠ ⌊ r₂ ⌋
merge-fail→⋠ {r₁} {r₂} {p₁} {p₂} eq ≼₁ with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
merge-fail→⋠ {r₁} {r₂} {p₁} {p₂} () ≼₁ | yes _
merge-fail→⋠ {r₁} {r₂} {p₁} {p₂} eq ≼₁ | no ⋠₁ = ⋠₁ ≼₁

⋠→merge-fail
  : ∀ {r₁ r₂ p₁ p₂}
  → ⌊ p₁ ⌋ ⋠ ⌊ r₂ ⌋
  ----------------------------------
  → (r₁ , p₁) ⨾ (r₂ , p₂) ≡ nothing
⋠→merge-fail {r₁} {r₂} {p₁} {p₂} ⋠₁ with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
⋠→merge-fail {r₁} {r₂} {p₁} {p₂} ⋠₁ | yes ≼₁ = ⊥-elim (⋠₁ ≼₁)
⋠→merge-fail {r₁} {r₂} {p₁} {p₂} ⋠₁ | no _ = refl



⊢P→⊢p : ∀ {r p T S} → ⊢ᴾ (r , p) ⦂ ⟨ T ⇒ S ⟩ → ⊢ r ⦂ T × ⊢ p ⦂ S
⊢P→⊢p (⊢Pc x x₁ x₂) = x , x₁
⊢P→⊢p ⊢P? = ⊢? _ , ⊢? _

-- ctor-coercion-vec : ∀ {n} → Vec Variance n → Vec PartialElement n → Vec PartialElement n → Vec PPair n
-- ctor-coercion-vec [] [] [] = []
-- ctor-coercion-vec (Covariant ∷ vars) (p₁ ∷ ps₁) (p₂ ∷ ps₂) = (p₁ , p₂) ∷ ctor-coercion-vec vars ps₁ ps₂
-- ctor-coercion-vec (Contravariant ∷ vars) (p₁ ∷ ps₁) (p₂ ∷ ps₂) = (p₂ , p₁) ∷ ctor-coercion-vec vars ps₁ ps₂

-- ctor-coercion : (f : Constructor) → PPair → Maybe (Vec PPair (arity f))
-- ctor-coercion f (ctorᵖ g₁ ps₁ , ctorᵖ g₂ ps₂)
--   with f ≟-ctor g₁
-- ... | no _ = nothing
-- ... | yes refl
--   with f ≟-ctor g₂
-- ... | no _ = nothing
-- ... | yes refl = just (ctor-coercion-vec (variance f) ps₁ ps₂)
-- ctor-coercion f (ctorᵖ g₁ ps₁ , (ctor g₂ ps₂ ？))
--   with f ≟-ctor g₁
-- ... | no _ = nothing
-- ... | yes refl
--   with f ≟-ctor g₂
-- ... | no _ = nothing
-- ... | yes refl = just (ctor-coercion-vec (variance f) ps₁ (map _？ ps₂))
-- ctor-coercion f (p₁ , p₂) = nothing

-- infix 6 _▹_

-- data _▹_ : OpenElement → OpenElement → Set where
--   ▹⋆ : ∀ f → ⋆ ▹ ctorᵒ f (Data.Vec.replicate (arity f) ⋆)
--   ▹⋆ : ∀ f es → ctorᵒ f es ▹ ctorᵒ f es
  

-- test
--   : ∀ {P T S f PS}
--   → ⊢ᴾ P ⦂ ⟨ T ⇒ S ⟩
--   → ctor-coercion f P ≡ just PS
--   → All (λ P₁ → ∃[ T₁ ] ∃[ S₁ ] (⊢ᴾ P₁ ⦂ ⟨ T₁ ⇒ S₁ ⟩)) PS
-- test P = {!   !}