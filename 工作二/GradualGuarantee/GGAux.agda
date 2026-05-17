open import Data.Nat using (ℕ; suc)
open import Data.List
open import Data.List.Properties using (reverse-involutive; reverse-foldr; foldr-∷ʳ; foldl-∷ʳ; foldr-ʳ++; foldr-++; foldl-ʳ++)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_,_; ∃-syntax; _×_; proj₂)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Empty using (⊥-elim)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Function using (flip; _∘_; case_of_)

-- import Data.Vec.Base

open import Label.SecurityLattice

module GradualGuarantee.GGAux
  {{ 𝓛 : Lattice }}
  where

open import Label.PLabel
open import Type.Type
open import CastCalculus.Syntax
open import Type.Context
open import CastCalculus.HeapContext
open import Label.Precision
open import Type.Precision
open import Type.ContextPrecision
open import Coercion.CLabel
open import Coercion.Coercion
open import Coercion.Precision
open import CastCalculus.Substitution
open import CastCalculus.SemanticAux
open import CastCalculus.Typing
open import GradualGuarantee.Precision
open import GradualGuarantee.HeapContextPrecision
open import GradualGuarantee.PrecisionTyping
open import CastCalculus.TypeSafeAux

gg-r⇒r'
  : ∀ {Σ Σ'} {r r' r₁ : RawValue 0} {C C' R R' R₁ R₁'}
  → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ r ⊑ʳ r' ⦂ R ⊑ R'
  → ⊢ C ⊑C C' ⦂ R ⇒ R₁ ⊑ R' ⇒ R₁'
  → r 〈 C 〉C⟶ r₁
  -------------------------------------------------------------------
  → ∃[ r₁' ] r' 〈 C' 〉C⟶ r₁' × ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ r₁ ⊑ʳ r₁' ⦂ R₁ ⊑ R₁'

gg-r⇒r' ⊑ʳ-unit ⊑-CUnit rc-unit = _ , rc-unit , ⊑ʳ-unit
gg-r⇒r' ⊑ʳ-bool ⊑-CBool rc-bool = _ , rc-bool , ⊑ʳ-bool
gg-r⇒r' (⊑ʳ-ptr o∈Σ o∈Σ' ⊑in ⊑out) (⊑-CRef ⊑in' ⊑out') (rc-ref mg-in mg-out)
  with gg-coe-𝐜 ⊑in' ⊑in mg-in | gg-coe-𝐜 ⊑out ⊑out' mg-out
... | _ , mg-in' , ⊑in'' | _ , mg-out' , ⊑out''
  = _ , rc-ref mg-in' mg-out' , ⊑ʳ-ptr o∈Σ o∈Σ' ⊑in'' ⊑out''
gg-r⇒r' (⊑ʳ-lam ⊑c ⊑t ⊑arg ⊑ret) (⊑-CLam ⊑arg' ⊑c' ⊑ret') (rc-lam mg-arg mg-c mg-ret)
  with gg-coe-𝐜 ⊑arg' ⊑arg mg-arg | gg-coe ⊑c' ⊑c mg-c | gg-coe-𝐜 ⊑ret ⊑ret' mg-ret
... | _ , mg-arg' , ⊑arg'' | _ , mg-c' , ⊑c'' | _ , mg-ret' , ⊑ret''
  = _ , rc-lam mg-arg' mg-c' mg-ret' , ⊑ʳ-lam ⊑c'' ⊑t ⊑arg'' ⊑ret''

gg-v⇒v'-1
  : ∀ {Σ Σ'} {v v' v₁ : Value 0} {𝐜 𝐜' T T' S S'}
  → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'
  → ⊢ 𝐜 ⊑𝐜 𝐜' ⦂ T ⇒ S ⊑ T' ⇒ S'
  → v 〈 𝐜 〉𝐜⟶ v₁
  -------------------------------------------------------------------
  → ∃[ v₁' ] v' 〈 𝐜' 〉𝐜⟶ v₁' × ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v₁ ⊑ᵛ v₁' ⦂ S ⊑ S'

gg-v⇒v'-1 (⊑ᵛ-value ⊑r ⊑p) (⊑-coe ⊑C ⊑c) (rc-value r⇒ p⇒)
  with gg-r⇒r' ⊑r ⊑C r⇒ | gg-cast-coe-1 ⊑p ⊑c p⇒
... | _ , r'⇒ , ⊑r' | _ , p'⇒ , ⊑p'
  = _ , rc-value r'⇒ p'⇒ , ⊑ᵛ-value ⊑r' ⊑p'

gg-v⇒v'-2
  : ∀ {Σ Σ'} {v v' : Value 0} {𝐜 𝐜' T T' S S' P'}
  → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'
  → ⊢ 𝐜 ⊑𝐜 𝐜' ⦂ T ⇒ S ⊑ T' ⇒ S'
  → v' 〈 𝐜' 〉𝐜⟶blame P'
  -------------------------------------------------------------------
  → ∃[ P ] v 〈 𝐜 〉𝐜⟶blame P
gg-v⇒v'-2 (⊑ᵛ-value ⊑r ⊑p) (⊑-coe ⊑C ⊑c) (rc-blame p'⇒blame)
  with gg-cast-coe-2 ⊑p ⊑c p'⇒blame
... | _ , p⇒blame
  = _ , rc-blame p⇒blame

gg-v⇒v'-3
  : ∀ {Σ Σ'} {v v' v₁' : Value 0} {𝐜 𝐜' T T' S S'}
  → Σ ⊑ˢ Σ'
  → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'
  → ⊢ 𝐜 ⊑𝐜 𝐜' ⦂ T ⇒ S ⊑ T' ⇒ S'
  → v' 〈 𝐜' 〉𝐜⟶ v₁'
  -------------------------------------------------------------------
  → ∃[ v₁ ] v 〈 𝐜 〉𝐜⟶ v₁ × ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v₁ ⊑ᵛ v₁' ⦂ S ⊑ S'
  ⊎ ∃[ P ] v 〈 𝐜 〉𝐜⟶blame P
gg-v⇒v'-3 ⊑Σ ⊑v ⊑𝐜 v'⇒
  with ⊑𝐜→⊢𝐜 ⊑𝐜 | ⊑v→⊢v ∅⊑∅ ⊑Σ ⊑v
... | ⊢c , _ | ⊢v , _
  with v⇒v'-progress ⊢v ⊢c
... | inj₂ (_ , v⇒b) = inj₂ (_ , v⇒b)
... | inj₁ (_ , v⇒)
  with gg-v⇒v'-1 ⊑v ⊑𝐜 v⇒
... | _ , v'⇒' , ⊑v'
  with v⇒v'-det v'⇒ v'⇒'
... | refl = inj₁ (_ , v⇒ , ⊑v')

⊑ᵍ→⊑c
  : ∀ {g g' P P'}
  → g ⊑ᵍ g'
  -------------------------------------------------------------
  → ⊢ to-coe-g-1 g P ⊑ᶜ to-coe-g-1 g' P' ⦂ g ⇒ g ⊑ g' ⇒ g'
⊑ᵍ→⊑c {l x} ⊑ᵍ-⋆ = ⊑-c-⋆ (t-cp ≼-refl ⊢𝓁 ⊢𝓁)
⊑ᵍ→⊑c {⋆} ⊑ᵍ-⋆ = ⊑-c-⋆ t-c⋆
⊑ᵍ→⊑c ⊑ᵍ-l = ⊑-p-p ≼-refl ≼-refl (⊢-⊑-rᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑-rᵖ-𝓁) (⊢-⊑ᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑ᵖ-𝓁)

⊑ᵀ→⊑𝐜
  : ∀ {T T' P P'}
  → T ⊑ᵀ T'
  ------------------------------------------------
  → ⊢ to-coe-1 T P ⊑𝐜 to-coe-1 T' P' ⦂ T ⇒ T ⊑ T' ⇒ T'
⊑ᵀ→⊑𝐜 (⊑ᵀ-Type ⊑ᴿ-Bool ⊑g) = ⊑-coe ⊑-CBool (⊑ᵍ→⊑c ⊑g)
⊑ᵀ→⊑𝐜 (⊑ᵀ-Type ⊑ᴿ-Unit ⊑g) = ⊑-coe ⊑-CUnit (⊑ᵍ→⊑c ⊑g)
⊑ᵀ→⊑𝐜 (⊑ᵀ-Type (⊑ᴿ-Ref ⊑T) ⊑g) = ⊑-coe (⊑-CRef (⊑ᵀ→⊑𝐜 ⊑T) (⊑ᵀ→⊑𝐜 ⊑T)) (⊑ᵍ→⊑c ⊑g)
⊑ᵀ→⊑𝐜 (⊑ᵀ-Type (⊑ᴿ-[]→ ⊑T ⊑g' ⊑S) ⊑g) = ⊑-coe (⊑-CLam (⊑ᵀ→⊑𝐜 ⊑T) (⊑ᵍ→⊑c ⊑g') (⊑ᵀ→⊑𝐜 ⊑S)) (⊑ᵍ→⊑c ⊑g)

⊑-joinVP
  : ∀ {Σ Σ'} {v v' : Value 0} {T T' p p' g g'}
  → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'
  → ⊢ p ⊑ᵖ p' ⦂ g ⊑ᵍ g'
  ------------------------------------------------------------------------------
  → ∅ ⨾ ∅ ∣ Σ ⨾ Σ' ⊢ joinVP v p ⊑ᵛ joinVP v' p' ⦂ joinTG T g ⊑ joinTG T' g'
⊑-joinVP (⊑ᵛ-value ⊑r ⊑p) ⊑p' = ⊑ᵛ-value ⊑r (⊢⊔⊑ᵖ⊔ ⊑p ⊑p')