open import Data.Nat using (ℕ; suc; zero; _<_; s≤s; _≤_)
open import Data.Nat.Properties using (<⇒≤; ≤-refl)
open import Data.Integer using (ℤ)
open import Data.Float using (Float)
open import Data.Fin using (Fin; punchIn; punchOut) renaming (suc to fsuc; zero to fzero; _≟_ to _≟f_)
open import Agda.Primitive using (Level; lsuc)
open import Data.Product using (_×_; ∃-syntax; Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe
open import Data.Maybe.Properties using (just-injective)
open import Data.Unit using (tt) renaming (⊤ to True)
open import Data.Vec
open import Data.Vec.Relation.Unary.All using (All) renaming ([] to []All; _∷_ to _∷All_; map to all-map)
open import Data.List using (List) renaming ([] to []list; _∷_ to _∷list_)
open import Relation.Nullary using (Dec; ¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; refl; inspect; [_])
open import Function using (case_of_)
import Level

module ReferenceDGG1 where

open import Depends hiding (_≤_; ≤-refl)
open import ReferenceDependImpl using (reference-impl)
open import ClosedElement {{reference-impl}}
open import PartialElement {{reference-impl}}
open import OpenElement {{reference-impl}}
open import PartialPrecision {{reference-impl}}
open import PartialSemantic {{reference-impl}}

open import ReferenceSyntax
open import ReferenceAux
open import ReferenceTyping
open import ReferenceSemantic
open import ReferenceTypeSafe
open import ReferencePrecision
open import ReferenceDGG

cast-fail→mg-fail
  : ∀ {P₁ P₂ v bv}
  → cast-value P₂ (tm-cast v P₁) (v-cast bv P₁) ≡ nothing
  → P₁ ⨾ P₂ ≡ nothing
cast-fail→mg-fail {_ , p} {r , _} mg with ≼-dec ⌊ p ⌋ ⌊ r ⌋
... | yes ≼₁ = case mg of λ ()
... | no _ = refl

dgg-cast-rev
  : ∀ {P P' Σ Σ' T S T' S' v val v' val'}
  → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  → ⊢ P ⊑ᴾ P' ⦂ ⟨ T ⇒ S ⟩ ⊑ ⟨ T' ⇒ S' ⟩
  → cast-value P' v' val' ≡ nothing
  → cast-value P v val ≡ nothing
dgg-cast-rev {r₂ , p₂} {r₂' , p₂'} {val = v-cast _ (r₁ , p₁)} {val' = v-cast x (r₁' , p₁')} (⊢⊑cast ⊑v (_ , _ , _ , ⊑p')) (_ , _ , ⊑r , ⊑p) cast'
  with inspect ((r₁ , p₁) ⨾_) (r₂ , p₂) 
... | [ eq ]
  with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
... | yes ≼₁ = ⊥-elim (merge-fail→⋠ (cast-fail→mg-fail {r₁' , p₁'} {r₂' , p₂'} cast') (≼-trans (≼-trans (⊢⊑ᵖ→≼ ⊑p') ≼₁) (⊢⊑ʳ→≼ ⊑r)))
... | no _ = refl

dgg-legal-func-rev
  : ∀ {Σ Σ' v v' P P' T T' S S' S₁ S₂ S₁' S₂'}
  → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  → ⊢ P ⊑ᴾ P' ⦂ ⟨ T ⇒ S ⟩ ⊑ ⟨ T' ⇒ S' ⟩
  → S ▹ (S₁ ⇨ S₂)
  → S' ▹ (S₁' ⇨ S₂')
  → ¬ (∃[ P₁' ] ∃[ P₂' ] LegalFunc v' P' P₁' P₂')
  → ¬ (∃[ P₁ ] ∃[ P₂ ] LegalFunc v P P₁ P₂)
dgg-legal-func-rev ⊑v ⊑P ▹₁ ▹₂ not-legal-func' (_ , _ , legal-func)
  using _ , _ , ▹₃ , ⊢P₁ , ⊢P₂ ← legal-func-lemma legal-func (⊑P→⊢P ⊑P .proj₁) ▹₁
  using _ , _ , _ , _ , legal-func' , _ , _ , _ ← dgg-legal-func ⊑v ⊑P legal-func ▹₁ ▹₂ ▹₃ ⊢P₁ ⊢P₂
  = not-legal-func' (_ , _ , legal-func')

dgg-legal-ref-rev
  : ∀ {Σ Σ' v v' P P' T T' S S' S₁ S₂ S₁' S₂'}
  → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ v ⊑ v' ⦂ T ⊑ T'
  → ⊢ P ⊑ᴾ P' ⦂ ⟨ T ⇒ S ⟩ ⊑ ⟨ T' ⇒ S' ⟩
  → S ▹ TRef⟨ S₁ ∥ S₂ ⟩
  → S' ▹ TRef⟨ S₁' ∥ S₂' ⟩
  → ¬ (∃[ P₁' ] ∃[ P₂' ] LegalRef v' P' P₁' P₂')
  → ¬ (∃[ P₁ ] ∃[ P₂ ] LegalRef v P P₁ P₂)
dgg-legal-ref-rev ⊑v ⊑P ▹₁ ▹₂ not-legal-ref' (_ , _ , legal-ref)
  using _ , _ , ▹₃ , ⊢P₁ , ⊢P₂ ← legal-ref-lemma legal-ref (⊑P→⊢P ⊑P .proj₁) ▹₁
  using _ , _ , _ , _ , legal-ref' , _ , _ , _ ← dgg-legal-ref ⊑v ⊑P legal-ref ▹₁ ▹₂ ▹₃ ⊢P₁ ⊢P₂
  = not-legal-ref' (_ , _ , legal-ref')


dgg1
  : ∀ {Σ Σ' T T' t t' μ μ' }
  → μ' ∣ t' ⟶ᵉ μ' ∣ tm-error
  → Σ ⨾ Σ' ⊢ μ ⊑ᵘ μ'
  → ∅ ∣ ∅ ⨾ Σ ∣ Σ' ⊢ t ⊑ t' ⦂ T ⊑ T'
  --------------------------------------------------
  → μ ∣ t ⟶ᵉ μ ∣ tm-error
dgg1 (step-ctx-err-step {E'} t⟶e) ⊑μ ⊑plug
  with ⊑-is-plug-rev {E'} ⊑plug
...| _ , _ , refl , ⊑E , _
  using _ , _ , ⊑t , f ← ⊑-plug-any ⊑E ⊑plug
  = step-ctx-err-step (dgg1 t⟶e ⊑μ ⊑t)
dgg1 (step-ctx-err {E'}) ⊑μ ⊑plug
  with ⊑-is-plug-rev {E'} ⊑plug
...| _ , _ , refl , ⊑E , _ , _ , ()
dgg1 (step-cast-err val' cast') ⊑μ (⊢⊑cast ⊑t ⊑P)
  using val ← ⊑v→is-value-rev val' ⊑t
  = step-cast-err val (dgg-cast-rev {val = val} {val' = val'} ⊑t ⊑P cast')
dgg1 (step-β-cast-err x x₁ x₂) ⊑μ (⊢⊑app (⊢⊑cast ⊑t ⊑P) ⊑s ▹₁ ▹₂) = step-β-cast-err (⊑v→is-value-rev x (⊢⊑cast ⊑t ⊑P)) (⊑v→is-value-rev x₁ ⊑s) (dgg-legal-func-rev ⊑t ⊑P ▹₁ ▹₂ x₂)
dgg1 (step-deref-err val' not-legal-ref') ⊑μ (⊢⊑deref (⊢⊑cast ⊑t ⊑P) ▹₁ ▹₂) = step-deref-err (⊑v→is-value-rev val' (⊢⊑cast ⊑t ⊑P)) (dgg-legal-ref-rev ⊑t ⊑P ▹₁ ▹₂ not-legal-ref')
dgg1 (step-assign-cast-err x x₁ x₂) ⊑μ (⊢⊑assign (⊢⊑cast ⊑t ⊑P) ⊑s ▹₁ ▹₂)
  = step-assign-cast-err (⊑v→is-value-rev x (⊢⊑cast ⊑t ⊑P)) (⊑v→is-value-rev x₁ ⊑s) (dgg-legal-ref-rev ⊑t ⊑P ▹₁ ▹₂ x₂)
  