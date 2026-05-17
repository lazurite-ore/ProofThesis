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


module ReferenceTypeSafe where
open import Depends hiding (_≤_; ≤-refl)
open import ReferenceDependImpl using (reference-impl)
open import ClosedElement {{reference-impl}}
open import OpenElement {{reference-impl}}
open import PartialElement {{reference-impl}}
open import PartialSemantic {{reference-impl}}

open import ReferenceSyntax
open import ReferenceAux
open import ReferenceTyping
open import ReferenceSemantic

legal-func-lemma
  : ∀ {v P Parg Pret T S S₁ S₂}
  → LegalFunc v P Parg Pret
  → ⊢ᴾ P ⦂ ⟨ T ⇒ S ⟩
  → S ▹ S₁ ⇨ S₂
  -------------------------------
  → ∃[ T₁ ] ∃[ T₂ ]
      T ▹ T₁ ⇨ T₂
    × ⊢ᴾ Parg ⦂ ⟨ S₁ ⇒ T₁ ⟩
    × ⊢ᴾ Pret ⦂ ⟨ T₂ ⇒ S₂ ⟩
legal-func-lemma legalFunc (⊢Pc (⊢ctor {es = _ ∷ _ ∷ []} (⊢P₁ ∷All ⊢P₂ ∷All _)) (⊢ctor (⊢P₃ ∷All ⊢P₄ ∷All _)) (≼-ctor (cons ≼₁ (cons ≼₂ _)))) ▹⇨
  = _ , _ , ▹⇨ , ⊢Pc ⊢P₃ ⊢P₁ ≼₁ , ⊢Pc ⊢P₂ ⊢P₄ ≼₂
legal-func-lemma legalFunc？ (⊢Pc (⊢ctor {es = _ ∷ _ ∷ []} (⊢P₁ ∷All ⊢P₂ ∷All _)) (⊢? .(_ ⇨′ _)) (≼-ctor (cons ≼₁ (cons ≼₂ _)))) ▹⇨⋆
  = _ , _ , ▹⇨ , ⊢Pc (⊢? _) ⊢P₁ ≼₁ , ⊢Pc ⊢P₂ (⊢? _) ≼₂

legal-ref-lemma
  : ∀ {v P Pin Pout T S S₁ S₂}
  → LegalRef v P Pin Pout
  → ⊢ᴾ P ⦂ ⟨ T ⇒ S ⟩
  → S ▹ TRef⟨ S₁ ∥ S₂ ⟩
  -------------------------------
  → ∃[ T₁ ] ∃[ T₂ ]
      T ▹ TRef⟨ T₁ ∥ T₂ ⟩
    × ⊢ᴾ Pin ⦂ ⟨ S₁ ⇒ T₁ ⟩
    × ⊢ᴾ Pout ⦂ ⟨ T₂ ⇒ S₂ ⟩
legal-ref-lemma legalRef (⊢Pc (⊢ctor {es = _ ∷ _ ∷ []} (⊢P₁ ∷All ⊢P₂ ∷All _)) (⊢ctor (⊢P₃ ∷All ⊢P₄ ∷All _)) (≼-ctor (cons ≼₁ (cons ≼₂ _)))) ▹Ref
  = _ , _ , ▹Ref , ⊢Pc ⊢P₃ ⊢P₁ ≼₁ , ⊢Pc ⊢P₂ ⊢P₄ ≼₂
legal-ref-lemma legalRef？ (⊢Pc (⊢ctor {es = _ ∷ _ ∷ []} (⊢P₁ ∷All ⊢P₂ ∷All _)) (⊢? .(Ref′⟨ _ ∥ _ ⟩)) (≼-ctor (cons ≼₁ (cons ≼₂ _)))) ▹Ref⋆
  = _ , _ , ▹Ref , ⊢Pc (⊢? _) ⊢P₁ ≼₁ , ⊢Pc ⊢P₂ (⊢? _) ≼₂

cast-succ→mg-succ
  : ∀ {P₁ P₂ v bv v₁ val₁}
  → cast-value P₂ (tm-cast v P₁) (v-cast bv P₁) ≡ just (v₁ , val₁)
  → ∃[ P ] P₁ ⨾ P₂ ≡ just P
cast-succ→mg-succ {r₁ , p₁} {r₂ , p₂} eq with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋
cast-succ→mg-succ {r₁ , p₁} {r₂ , p₂} refl | yes _ = _ , refl
cast-succ→mg-succ {r₁ , p₁} {r₂ , p₂} () | no _

cast-pres
  : ∀ {P Σ T S v v₁ val val₁}
  → ∅ ⨾ Σ ⊢ v ⦂ S
  → ⊢ᴾ P ⦂ ⟨ S ⇒ T ⟩
  → cast-value P v val ≡ just (v₁ , val₁)
  --------------------------------------------
  → ∅ ⨾ Σ ⊢ v₁ ⦂ T
cast-pres {val = v-base v} ⊢v ⊢P refl = ⊢cast ⊢v ⊢P
cast-pres {r₂ , p₂} {val = v-cast v (r₁ , p₁)} (⊢cast ⊢v ⊢P₁) ⊢P₂ eq
  with cast-succ→mg-succ {r₁ , p₁} {r₂ , p₂} eq
... | P , mg
  using ⊢P ← pres ⊢P₁ ⊢P₂ mg
  with ≼-dec ⌊ p₁ ⌋ ⌊ r₂ ⌋ | eq
... | yes _ | refl
  rewrite just-injective mg
  = ⊢cast ⊢v ⊢P
... | no _ | ()

preservation
  : ∀ {Σ T t t₁ μ μ₁ }
  → μ ∣ t ⟶ μ₁ ∣ t₁
  → Σ ⊢ μ
  → ∅ ⨾ Σ ⊢ t ⦂ T
  ---------------------------
  → ∃[ Σ₁ ] Σ ⊆ Σ₁ × Σ₁ ⊢ μ₁ × ∅ ⨾ Σ₁ ⊢ t₁ ⦂ T
preservation (step-β val) ⊢μ (⊢app (⊢lam ⊢t) ⊢v ▹⇨)
  = _ , ⊆-refl , ⊢μ , ⊢subst-preserv ⊢t ⊢v
preservation (step-β-cast val legal-func) ⊢μ (⊢app (⊢cast ⊢t ⊢P) ⊢s ▹₁)
  with legal-func-lemma legal-func ⊢P ▹₁
... | T₁ , T₂ , ▹₂ , ⊢Parg , ⊢Pret
  = _ , ⊆-refl , ⊢μ , ⊢cast (⊢app ⊢t (⊢cast ⊢s ⊢Parg) ▹₂) ⊢Pret
preservation (step-ref val) ⊢μ (⊢ref ⊢t)
  = _ , ⊆-new ⊢μ , ⊢μ-new ⊢t ⊢μ , ⊢ptr Hereˢ
preservation (step-deref o∈μ) ⊢μ (⊢deref (⊢ptr o∈Σ) ▹Ref)
  using _ , _ , o∈μ' , ⊢v ← ⊢μ o∈Σ
  with ∈μ-det o∈μ o∈μ'
... | refl
  = _ , ⊆-refl , ⊢μ , ⊢v
preservation (step-deref-cast legal-ref) ⊢μ (⊢deref (⊢cast ⊢t ⊢P) ▹₁)
  with legal-ref-lemma legal-ref ⊢P ▹₁
... | T₁ , T₂ , ▹₂ , ⊢Pin , ⊢Pout
  = _ , ⊆-refl , ⊢μ , ⊢cast (⊢deref ⊢t ▹₂) ⊢Pout
preservation (step-assign val o∈μ) ⊢μ (⊢assign (⊢ptr o∈Σ) ⊢v ▹Ref)
  = _ , ⊆-refl , ⊢μ-update ⊢v ⊢μ o∈Σ o∈μ , ⊢unit
preservation (step-assign-cast val legal-ref) ⊢μ (⊢assign (⊢cast ⊢t ⊢P) ⊢v ▹₁)
  with legal-ref-lemma legal-ref ⊢P ▹₁
... | T₁ , T₂ , ▹₂ , ⊢Pin , ⊢Pout
  = _ , ⊆-refl , ⊢μ , ⊢assign ⊢t (⊢cast ⊢v ⊢Pin) ▹₂
preservation (step-cast val x) ⊢μ (⊢cast ⊢v ⊢P)
  = _ , ⊆-refl , ⊢μ , cast-pres {val = val} ⊢v ⊢P x
preservation (step-ctx {E} t⟶t₁) ⊢μ ⊢plug
  using _ , ⊢t , f ← ⊢plug-any {E} ⊢plug
  using _ , ⊆Σ₁ , ⊢μ₁ , ⊢t₁ ← preservation t⟶t₁ ⊢μ ⊢t
  = _ , ⊆Σ₁ , ⊢μ₁ , f ⊆Σ₁ ⊢t₁

data Progress : Heap → Term 0 → Set where
  step : ∀ {μ μ₁ t t₁} → μ ∣ t ⟶ μ₁ ∣ t₁ → Progress μ t
  done : ∀ {μ v} → IsValue v → Progress μ v
  error : ∀ {μ} → Progress μ tm-error
  step-error : ∀ {μ t} → μ ∣ t ⟶ᵉ μ ∣ tm-error → Progress μ t

legal-func-lemma-1
  : ∀ {Σ v P T S}
  → ∅ ⨾ Σ ⊢ v ⦂ T
  → ⊢ᴾ P ⦂ ⟨ T ⇒ S ⟩ 
  → IsValue (tm-cast v P)
  → Dec (∃[ P₁ ] ∃[ P₂ ] LegalFunc v P P₁ P₂)
legal-func-lemma-1 ⊢v ⊢P (v-cast (bv-int z) _) = no λ ()
legal-func-lemma-1 ⊢v ⊢P (v-cast (bv-float f) _) = no λ ()
legal-func-lemma-1 ⊢v ⊢P (v-cast bv-unit _) = no λ ()
legal-func-lemma-1 ⊢v ⊢P (v-cast (bv-ptr o) _) = no λ ()
legal-func-lemma-1 (⊢lam ⊢v) (⊢Pc (⊢ctor x) ⊢⊤ x₂) (v-cast (bv-lam T t) _) = no λ ()
legal-func-lemma-1 (⊢lam ⊢v) (⊢Pc (⊢ctor {ReferenceDependImpl.Func} {P₁ ∷ P₂ ∷ []} x) (⊢ctor {ReferenceDependImpl.Func} {P₃ ∷ P₄ ∷ []} x₁) (≼-ctor (cons ≼₁ (cons ≼₂ _)))) (v-cast (bv-lam T t) _) = yes (_ , _ , legalFunc)
legal-func-lemma-1 (⊢lam ⊢v) (⊢Pc (⊢ctor {ReferenceDependImpl.Func} {P₁ ∷ P₂ ∷ []} x) (⊢? (ctor ReferenceDependImpl.Func (P₃ ∷ P₄ ∷ []))) (≼-ctor (cons ≼₁ (cons ≼₂ _)))) (v-cast (bv-lam T t) _) = yes (_ , _ , legalFunc？)
legal-func-lemma-1 (⊢lam ⊢v) (⊢Pc (⊢ctor {ReferenceDependImpl.Func} {P₁ ∷ P₂ ∷ []} x) (⊢? ⊤) ≼-⊤) (v-cast (bv-lam T t) _) = no λ ()


legal-ref-lemma-1
  : ∀ {Σ v P T S}
  → ∅ ⨾ Σ ⊢ v ⦂ T
  → ⊢ᴾ P ⦂ ⟨ T ⇒ S ⟩ 
  → IsValue (tm-cast v P)
  → Dec (∃[ P₁ ] ∃[ P₂ ] LegalRef v P P₁ P₂)
legal-ref-lemma-1 ⊢v ⊢P (v-cast (bv-int z) _) = no λ ()
legal-ref-lemma-1 ⊢v ⊢P (v-cast (bv-float f) _) = no λ ()
legal-ref-lemma-1 ⊢v ⊢P (v-cast bv-unit _) = no λ ()
legal-ref-lemma-1 ⊢v ⊢P (v-cast (bv-lam T t) _) = no λ ()
legal-ref-lemma-1 (⊢ptr o∈Σ) (⊢Pc (⊢ctor x) ⊢⊤ x₂) (v-cast (bv-ptr o) _) = no λ ()
legal-ref-lemma-1 (⊢ptr o∈Σ) (⊢Pc (⊢ctor {ReferenceDependImpl.Ref} {P₁ ∷ P₂ ∷ []} x) (⊢ctor {ReferenceDependImpl.Ref} {P₃ ∷ P₄ ∷ []} x₁) (≼-ctor (cons ≼₁ (cons ≼₂ _)))) (v-cast (bv-ptr o) _) = yes (_ , _ , legalRef)
legal-ref-lemma-1 (⊢ptr o∈Σ) (⊢Pc (⊢ctor {ReferenceDependImpl.Ref} {P₁ ∷ P₂ ∷ []} x) (⊢? (ctor ReferenceDependImpl.Ref (P₃ ∷ P₄ ∷ []))) (≼-ctor (cons ≼₁ (cons ≼₂ _)))) (v-cast (bv-ptr o) _) = yes (_ , _ , legalRef？)
legal-ref-lemma-1 (⊢ptr o∈Σ) (⊢Pc (⊢ctor {ReferenceDependImpl.Ref} {P₁ ∷ P₂ ∷ []} x) (⊢? ⊤) ≼-⊤) (v-cast (bv-ptr o) _) = no λ ()

  

progress
  : ∀ {Σ μ T t}
  → Σ ⊢ μ
  → ∅ ⨾ Σ ⊢ t ⦂ T
  ---------------------------
  → Progress μ t
progress ⊢μ ⊢int = done (v-base (bv-int _))
progress ⊢μ ⊢float = done (v-base (bv-float _))
progress ⊢μ ⊢unit = done (v-base bv-unit)
progress ⊢μ (⊢lam ⊢t) = done (v-base (bv-lam _ _))
progress ⊢μ (⊢ptr x) = done (v-base (bv-ptr _))
progress ⊢μ ⊢error = error
progress ⊢μ (⊢app ⊢t ⊢s T▹S) with progress ⊢μ ⊢t
progress ⊢μ (⊢app ⊢t ⊢s T▹S) | step t⟶t₁ = step (step-ctx {E = ec-app-l _ _} t⟶t₁)
progress ⊢μ (⊢app ⊢t ⊢s T▹S) | error = step-error (step-ctx-err {E = ec-app-l _ _})
progress ⊢μ (⊢app ⊢t ⊢s T▹S) | step-error t⟶e = step-error (step-ctx-err-step {E = ec-app-l _ _} t⟶e)
progress ⊢μ (⊢app (⊢lam ⊢t) ⊢s T▹S) | done val@(v-base x)
  with progress ⊢μ ⊢s
... | step s⟶s₁ = step (step-ctx {E = ec-app-r _ val _} s⟶s₁)
... | error = step-error (step-ctx-err {E = ec-app-r _ val _})
... | done vs = step (step-β vs)
... | step-error t⟶e = step-error (step-ctx-err-step {E = ec-app-r _ val _} t⟶e)
progress ⊢μ (⊢app (⊢cast ⊢t ⊢P) ⊢s T▹S) | done val@(v-cast x p)
  with progress ⊢μ ⊢s
... | step s⟶s₁ = step (step-ctx {E = ec-app-r _ val _} s⟶s₁)
... | error = step-error (step-ctx-err {E = ec-app-r _ val _})
... | step-error t⟶e = step-error (step-ctx-err-step {E = ec-app-r _ val _} t⟶e)
progress ⊢μ (⊢app (⊢cast ⊢t ⊢P) ⊢s T▹S) | done val@(v-cast x _) | done vs
  -- = {!   !}
  with legal-func-lemma-1 ⊢t ⊢P val
... | yes (_ , _ , legal-func) = step (step-β-cast vs legal-func)
... | no ne = step-error (step-β-cast-err val vs ne)
progress ⊢μ (⊢ref ⊢t) with progress ⊢μ ⊢t
... | step t⟶t₁ = step (step-ctx {E = ec-ref _} t⟶t₁)
... | error = step-error step-ctx-err
... | done val = step (step-ref val)
... | step-error t⟶e = step-error (step-ctx-err-step {E = ec-ref _} t⟶e)
progress ⊢μ (⊢deref ⊢t T▹S) with progress ⊢μ ⊢t
progress ⊢μ (⊢deref ⊢t T▹S) | step t⟶t₁ = step (step-ctx {E = ec-deref _} t⟶t₁)
progress ⊢μ (⊢deref ⊢t T▹S) | error = step-error step-ctx-err
progress ⊢μ (⊢deref ⊢t T▹S) | step-error t⟶e = step-error (step-ctx-err-step {E = ec-deref _} t⟶e)
-- progress ⊢μ (⊢deref ⊢t T▹S) | done v = {!   !}
progress ⊢μ (⊢deref (⊢ptr o∈Σ) T▹S) | done (v-base (bv-ptr o))
  using _ , _ , o∈μ , _ ← ⊢μ o∈Σ
  = step (step-deref o∈μ)
progress ⊢μ (⊢deref (⊢cast ⊢t ⊢P) T▹S) | done val@(v-cast bv P)
  with legal-ref-lemma-1 ⊢t ⊢P val
... | yes (_ , _ , legal-ref) = step (step-deref-cast legal-ref)
... | no ne = step-error (step-deref-err val ne)
progress ⊢μ (⊢assign ⊢t ⊢s T▹S) with progress ⊢μ ⊢t
progress ⊢μ (⊢assign ⊢t ⊢s T▹S) | step t⟶t₁ = step (step-ctx {E = ec-assign-l _ _} t⟶t₁)
progress ⊢μ (⊢assign ⊢t ⊢s T▹S) | error = step-error (step-ctx-err {E = ec-assign-l _ _})
progress ⊢μ (⊢assign ⊢t ⊢s T▹S) | step-error t⟶e = step-error (step-ctx-err-step {E = ec-assign-l _ _} t⟶e)
progress ⊢μ (⊢assign ⊢t ⊢s T▹S) | done val with progress ⊢μ ⊢s
progress ⊢μ (⊢assign ⊢t ⊢s T▹S) | done val | step s⟶s₁ = step (step-ctx {E = ec-assign-r _ val _} s⟶s₁)
progress ⊢μ (⊢assign ⊢t ⊢s T▹S) | done val | error = step-error (step-ctx-err {E = ec-assign-r _ val _})
progress ⊢μ (⊢assign ⊢t ⊢s T▹S) | done val | step-error t⟶e = step-error (step-ctx-err-step {E = ec-assign-r _ val _} t⟶e)
progress ⊢μ (⊢assign (⊢ptr o∈Σ) ⊢s T▹S) | done (v-base bv) | done val-s
  using _ , _ , o∈μ , _ ← ⊢μ o∈Σ
  = step (step-assign val-s o∈μ)
progress ⊢μ (⊢assign (⊢cast ⊢t ⊢P) ⊢s T▹S) | done val@(v-cast bv p) | done val-s
  with legal-ref-lemma-1 ⊢t ⊢P val
... | yes (_ , _ , legal-ref) = step (step-assign-cast val-s legal-ref)
... | no ne = step-error (step-assign-cast-err val val-s ne)
progress ⊢μ (⊢cast {P = P} ⊢t ⊢P) with progress ⊢μ ⊢t
... | step t⟶t₁ = step (step-ctx {E = ec-cast _ _} t⟶t₁)
... | error = step-error step-ctx-err
... | step-error t⟶e = step-error (step-ctx-err-step {E = ec-cast _ _} t⟶e)
... | done val
  with cast-value P _ val | inspect (cast-value P _) val
... | just (v₁ , val₁) | [ eq ] = step (step-cast val eq)
... | nothing | [ eq ] = step-error (step-cast-err val eq)
