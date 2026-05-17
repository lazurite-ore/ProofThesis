open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Fin using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List using (List)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_×_; _,_; ∃-syntax; proj₁; proj₂)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

open import Common
open import Label.SecurityLattice


module Coercion.Precision {{𝓛 : Lattice}} where

open import Label.PLabel
open import Label.Precision
open import Type.Type
open import Type.Precision
open import Coercion.CLabel
open import Coercion.Coercion

infix 4 ⊢_⊑ᶜ_⦂_⇒_⊑_⇒_
infix 4 ⊢_⊑C_⦂_⇒_⊑_⇒_
infix 4 ⊢_⊑𝐜_⦂_⇒_⊑_⇒_

data ⊢_⊑ᶜ_⦂_⇒_⊑_⇒_ : CLabel → CLabel → GLabel → GLabel → GLabel → GLabel → Set where
  ⊑-b-c
    : ∀ {c' p̂ g₁ g₂ g₁' g₂' P P'}
    → ⊢ p̂ ⦂ g₁
    → ⊢ c' ⦂ g₁' ⇒ g₂'
    → g₁ ⊑ᵍ g₁'
    → g₂ ⊑ᵍ g₂'
    -------------------------------------------------
    → ⊢ cb p̂ P P' g₂ ⊑ᶜ c' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
  
  ⊑-c-⋆
    : ∀ {c g₁ g₂}
    → ⊢ c ⦂ g₁ ⇒ g₂
    ----------------------------------
    → ⊢ c ⊑ᶜ c⋆ ⦂ g₁ ⇒ g₂ ⊑ ⋆ ⇒ ⋆
  
  ⊑-p-p
    : ∀ {p₁ p₂ p₁' p₂' g₁ g₂ g₁' g₂' P P'}
    → ⌊ p₁ ⌋ ≼ ⌊ p₂ ⌋
    → ⌊ p₁' ⌋ ≼ ⌊ p₂' ⌋
    → ⊢ p₁ ⊑-rᵖ p₁' ⦂ g₁ ⊑ᵍ g₁'
    → ⊢ p₂ ⊑ᵖ p₂' ⦂ g₂ ⊑ᵍ g₂'
    -----------------------------------------------------------
    → ⊢ cp p₁ P p₂ ⊑ᶜ cp p₁' P' p₂' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
  

data ⊢_⊑C_⦂_⇒_⊑_⇒_ : RawCoercion → RawCoercion → RawType → RawType → RawType → RawType → Set
data ⊢_⊑𝐜_⦂_⇒_⊑_⇒_ : Coercion → Coercion → Type → Type → Type → Type → Set

data ⊢_⊑C_⦂_⇒_⊑_⇒_ where
  ⊑-CUnit
    --------------------------------------------------
    : ⊢ CUnit ⊑C CUnit ⦂ Unit ⇒ Unit ⊑ Unit ⇒ Unit

  ⊑-CBool
    --------------------------------------------------
    : ⊢ CBool ⊑C CBool ⦂ Bool ⇒ Bool ⊑ Bool ⇒ Bool
  
  ⊑-CRef
    : ∀ {cin cout cin' cout' T T' S S'}
    → ⊢ cin ⊑𝐜 cin' ⦂ T ⇒ S ⊑ T' ⇒ S'
    → ⊢ cout ⊑𝐜 cout' ⦂ S ⇒ T ⊑ S' ⇒ T'
    ---------------------------------------------------------------------------
    → ⊢ CRef cin cout ⊑C CRef cin' cout' ⦂ Ref S ⇒ Ref T ⊑ Ref S' ⇒ Ref T'
  
  ⊑-CLam
    : ∀ {carg cret carg' cret' c c' T₁ T₂ T₁' T₂' S₁ S₂ S₁' S₂' g₁ g₂ g₁' g₂'}
    → ⊢ carg ⊑𝐜 carg' ⦂ T₂ ⇒ T₁ ⊑ T₂' ⇒ T₁'
    → ⊢ c ⊑ᶜ c' ⦂ g₂ ⇒ g₁ ⊑ g₂' ⇒ g₁'
    → ⊢ cret ⊑𝐜 cret' ⦂ S₁ ⇒ S₂ ⊑ S₁' ⇒ S₂'
    ----------------------------------------------------------------------------------
    → ⊢ CLam carg c cret ⊑C CLam carg' c' cret'
      ⦂ T₁ -[ g₁ ]→ S₁ ⇒ T₂ -[ g₂ ]→ S₂ ⊑ T₁' -[ g₁' ]→ S₁' ⇒ T₂' -[ g₂' ]→ S₂'

data ⊢_⊑𝐜_⦂_⇒_⊑_⇒_ where
  ⊑-coe
    : ∀ {C C' c c' R₁ R₂ R₁' R₂' g₁ g₂ g₁' g₂'}
    → ⊢ C ⊑C C' ⦂ R₁ ⇒ R₂ ⊑ R₁' ⇒ R₂'
    → ⊢ c ⊑ᶜ c' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
    ---------------------------------------------------------------------------------
    → ⊢ C ofᶜ c ⊑𝐜 C' ofᶜ c' ⦂ R₁ ofᵀ g₁ ⇒ R₂ ofᵀ g₂ ⊑ R₁' ofᵀ g₁' ⇒ R₂' ofᵀ g₂'

⊑ᶜ→⊑ᵍ
  : ∀ {g₁ g₂ g₁' g₂' c c'}
  → ⊢ c ⊑ᶜ c' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
  -------------------------------------
  → g₁ ⊑ᵍ g₁' × g₂ ⊑ᵍ g₂'
⊑ᶜ→⊑ᵍ (⊑-b-c _ x x₁ x₂) = x₁ , x₂
⊑ᶜ→⊑ᵍ (⊑-c-⋆ x) = ⊑ᵍ-⋆ , ⊑ᵍ-⋆
⊑ᶜ→⊑ᵍ (⊑-p-p x x₁ x₂ x₃) = ⊢⊑-rᵖ→⊑ᵍ x₂ , ⊢⊑ᵖ→⊑ᵍ x₃
-- ⊑ᶜ→⊑ᵍ (⊑-c _ _ ⊑g₁ ⊑g₂) = ⊑g₁ , ⊑g₂

⊑𝐜→⊑ᵀ
  : ∀ {T₁ T₂ T₁' T₂' 𝐜 𝐜'}
  → ⊢ 𝐜 ⊑𝐜 𝐜' ⦂ T₁ ⇒ T₂ ⊑ T₁' ⇒ T₂'
  -------------------------------------
  → T₁ ⊑ᵀ T₁' × T₂ ⊑ᵀ T₂'

⊑C→⊑ᴿ
  : ∀ {R₁ R₂ R₁' R₂' C C'}
  → ⊢ C ⊑C C' ⦂ R₁ ⇒ R₂ ⊑ R₁' ⇒ R₂'
  -------------------------------------
  → R₁ ⊑ᴿ R₁' × R₂ ⊑ᴿ R₂'

⊑C→⊑ᴿ ⊑-CUnit = ⊑ᴿ-Unit , ⊑ᴿ-Unit
⊑C→⊑ᴿ ⊑-CBool = ⊑ᴿ-Bool , ⊑ᴿ-Bool
⊑C→⊑ᴿ (⊑-CRef ⊑in ⊑out)
  with ⊑𝐜→⊑ᵀ ⊑in
... | ⊑T , ⊑S = ⊑ᴿ-Ref ⊑S , ⊑ᴿ-Ref ⊑T
⊑C→⊑ᴿ (⊑-CLam ⊑arg ⊑c ⊑ret)
  with ⊑𝐜→⊑ᵀ ⊑arg | ⊑ᶜ→⊑ᵍ ⊑c | ⊑𝐜→⊑ᵀ ⊑ret
... | ⊑T₂ , ⊑T₁ | ⊑g₂ , ⊑g₁ | ⊑S₁ , ⊑S₂
  = ⊑ᴿ-[]→ ⊑T₁ ⊑g₁ ⊑S₁ , ⊑ᴿ-[]→ ⊑T₂ ⊑g₂ ⊑S₂

⊑𝐜→⊑ᵀ (⊑-coe ⊑C ⊑c)
  with ⊑C→⊑ᴿ ⊑C | ⊑ᶜ→⊑ᵍ ⊑c
... | ⊑R₁ , ⊑R₂ | ⊑g₁ , ⊑g₂
  = ⊑ᵀ-Type ⊑R₁ ⊑g₁ , ⊑ᵀ-Type ⊑R₂ ⊑g₂

⊑ᶜ→⊢c
  : ∀ {g₁ g₂ g₁' g₂' c c'}
  → ⊢ c ⊑ᶜ c' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
  ---------------------------------------
  → ⊢ c ⦂ g₁ ⇒ g₂ × ⊢ c' ⦂ g₁' ⇒ g₂'
⊑ᶜ→⊢c (⊑-b-c ⊢p̂ ⊢c' _ _) = t-cb ⊢p̂ , ⊢c'
⊑ᶜ→⊢c (⊑-c-⋆ x) = x , t-c⋆
⊑ᶜ→⊢c (⊑-p-p x x₁ (⊢-⊑-rᵖ-⊑ᵍ x₂ x₆ x₇) (⊢-⊑ᵖ-⊑ᵍ x₃ x₄ x₅)) = t-cp x x₂ x₃ , t-cp x₁ x₆ x₄

⊑𝐜→⊢𝐜
  : ∀ {T₁ T₂ T₁' T₂' 𝐜 𝐜'}
  → ⊢ 𝐜 ⊑𝐜 𝐜' ⦂ T₁ ⇒ T₂ ⊑ T₁' ⇒ T₂'
  --------------------------------------
  → ⊢𝐜 𝐜 ⦂ T₁ ⇒ T₂ × ⊢𝐜 𝐜' ⦂ T₁' ⇒ T₂'

⊑C→⊢C
  : ∀ {R₁ R₂ R₁' R₂' C C'}
  → ⊢ C ⊑C C' ⦂ R₁ ⇒ R₂ ⊑ R₁' ⇒ R₂'
  ---------------------------------------
  → ⊢C C ⦂ R₁ ⇒ R₂ × ⊢C C' ⦂ R₁' ⇒ R₂'

⊑C→⊢C ⊑-CUnit = t-cunit , t-cunit
⊑C→⊢C ⊑-CBool = t-cbool , t-cbool
⊑C→⊢C (⊑-CRef ⊑in ⊑out)
  with ⊑𝐜→⊢𝐜 ⊑in | ⊑𝐜→⊢𝐜 ⊑out
... | ⊢in , ⊢in' | ⊢out , ⊢out'
  = t-cref ⊢in ⊢out , t-cref ⊢in' ⊢out'
⊑C→⊢C (⊑-CLam ⊑arg ⊑c ⊑ret)
  with ⊑𝐜→⊢𝐜 ⊑arg | ⊑ᶜ→⊢c ⊑c | ⊑𝐜→⊢𝐜 ⊑ret
... | ⊢arg , ⊢arg' | ⊢c , ⊢c' | ⊢ret , ⊢ret'
  = t-clam ⊢arg ⊢c ⊢ret , t-clam ⊢arg' ⊢c' ⊢ret'

⊑𝐜→⊢𝐜 (⊑-coe ⊑C ⊑c) 
  with ⊑C→⊢C ⊑C | ⊑ᶜ→⊢c ⊑c
... | ⊢C , ⊢C' | ⊢c , ⊢c'
  = t-coe ⊢C ⊢c , t-coe ⊢C' ⊢c'

gg-coe
  : ∀ {c₁ c₂ c₃ c₁' c₂' g₁ g₂ g₃ g₁' g₂' g₃'}
  → ⊢ c₁ ⊑ᶜ c₁' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
  → ⊢ c₂ ⊑ᶜ c₂' ⦂ g₂ ⇒ g₃ ⊑ g₂' ⇒ g₃'
  → c₁ ⨾c c₂ ⇒ c₃
  ---------------------------------------------------------------------
  → ∃[ c₃' ] c₁' ⨾c c₂' ⇒ c₃' × ⊢ c₃ ⊑ᶜ c₃' ⦂ g₁ ⇒ g₃ ⊑ g₁' ⇒ g₃'
gg-coe cc cc' (⨾c-b x)
  with ⊑ᶜ→⊢c cc | ⊑ᶜ→⊢c cc'
... | ⊢c₁ , ⊢c₁' | ⊢c₂ , ⊢c₂'
  with merge-progress ⊢c₁ ⊢c₂ | merge-progress ⊢c₁' ⊢c₂'
... | _ , mg , ⊢c₃ | _ , mg' , ⊢c₃'
  with ⨾c-det (⨾c-b x) mg
... | refl
  with ⊢c₃
... | t-cb ⊢p̂
  = _ , mg' , ⊑-b-c ⊢p̂ ⊢c₃' (proj₁ (⊑ᶜ→⊑ᵍ cc)) (proj₂ (⊑ᶜ→⊑ᵍ cc'))
gg-coe cc cc' m@⨾c-⋆-b
  with ⊑ᶜ→⊢c cc | ⊑ᶜ→⊢c cc'
... | ⊢c₁ , ⊢c₁' | ⊢c₂@(t-cb _) , ⊢c₂'
  with merge-progress ⊢c₁ ⊢c₂ | merge-progress ⊢c₁' ⊢c₂'
... | _ , mg , ⊢c₃@(t-cb _) | _ , mg' , ⊢c₃'
  with ⨾c-det m mg | ⊢c₁
... | refl  | t-c⋆
  = _ , mg' , ⊑-b-c ⊢𝓅 ⊢c₃' (proj₁ (⊑ᶜ→⊑ᵍ cc)) (proj₂ (⊑ᶜ→⊑ᵍ cc'))
gg-coe cc cc' m@(⨾c-p-b x)
  with ⊑ᶜ→⊢c cc | ⊑ᶜ→⊢c cc'
... | ⊢c₁ , ⊢c₁' | ⊢c₂@(t-cb _) , ⊢c₂'
  with merge-progress ⊢c₁ ⊢c₂ | merge-progress ⊢c₁' ⊢c₂'
... | _ , mg , ⊢c₃@(t-cb _) | _ , mg' , ⊢c₃'
  with ⨾c-det m mg | ⊢c₁
... | refl | t-cp _ ⊢p̂ _
  = _ , mg' , ⊑-b-c ⊢p̂ ⊢c₃' (proj₁ (⊑ᶜ→⊑ᵍ cc)) (proj₂ (⊑ᶜ→⊑ᵍ cc'))
gg-coe cc cc' m@(⨾c-p-b-blame x)
  with ⊑ᶜ→⊢c cc | ⊑ᶜ→⊢c cc'
... | ⊢c₁ , ⊢c₁' | ⊢c₂@(t-cb _) , ⊢c₂'
  with merge-progress ⊢c₁ ⊢c₂ | merge-progress ⊢c₁' ⊢c₂'
... | _ , mg , ⊢c₃@(t-cb _) | _ , mg' , ⊢c₃'
  with ⨾c-det m mg | ⊢c₁
... | refl | t-cp _ ⊢p̂ _
  = _ , mg' , ⊑-b-c ⊢p̂ ⊢c₃' (proj₁ (⊑ᶜ→⊑ᵍ cc)) (proj₂ (⊑ᶜ→⊑ᵍ cc'))
gg-coe (⊑-c-⋆ t-c⋆) (⊑-c-⋆ t-c⋆) ⨾c-⋆-⋆ = _ , ⨾c-⋆-⋆ , ⊑-c-⋆ t-c⋆
gg-coe (⊑-c-⋆ ⊢c₁) (⊑-c-⋆ t-c⋆) m@⨾c-p-⋆
  with merge-progress ⊢c₁ t-c⋆
... | _ , mg , ⊢c₃
  with ⨾c-det m mg
... | refl = _ , ⨾c-⋆-⋆ , ⊑-c-⋆ ⊢c₃
gg-coe (⊑-p-p p̂≼p p̂'≼p' ⊑p̂ (⊢-⊑ᵖ-⊑ᵍ _ _ (⊑ᵖ-𝓅-𝓅' p≼p'))) (⊑-c-⋆ t-c⋆) m@⨾c-p-⋆
  = _ , ⨾c-p-⋆ , ⊑-p-p p̂≼p p̂'≼p' ⊑p̂ (⊢-⊑ᵖ-⊑ᵍ ⊢𝓅 ⊢𝓅 (⊑ᵖ-𝓅-𝓅' p≼p'))
gg-coe (⊑-c-⋆ t-c⋆) (⊑-c-⋆ (t-cp p̂'≼p' _ ⊢p')) ⨾c-⋆-p
  = _ , ⨾c-⋆-⋆ , ⊑-c-⋆ (t-cp p̂'≼p' ⊢𝓅 ⊢p')
gg-coe (⊑-c-⋆ t-c⋆) (⊑-p-p p̂≼p p̂'≼p' (⊢-⊑-rᵖ-⊑ᵍ _ _ (⊑-rᵖ-𝓅-𝓅' p≼p')) ⊑p) ⨾c-⋆-p
  = _ , ⨾c-⋆-p , ⊑-p-p p̂≼p p̂'≼p' (⊢-⊑-rᵖ-⊑ᵍ ⊢𝓅 ⊢𝓅 (⊑-rᵖ-𝓅-𝓅' p≼p')) ⊑p
gg-coe (⊑-c-⋆ ⊢c₁) (⊑-c-⋆ ⊢c₂) m@(⨾c-p-p p≼p̂)
  with merge-progress ⊢c₁ ⊢c₂
... | _ , mg , ⊢c₃
  with ⨾c-det m mg
... | refl = _ , ⨾c-⋆-⋆ , ⊑-c-⋆ ⊢c₃
gg-coe (⊑-p-p p̂≼p p̂'≼p' ⊑p̂ ⊑p) (⊑-c-⋆ (t-cp ≼p _ ⊢p)) m@(⨾c-p-p p≼p̂)
  with ⊢p
... | ⊢𝓁
  = _ , ⨾c-p-⋆ , ⊑-p-p (≼-trans p̂≼p (≼-trans p≼p̂ ≼p)) p̂'≼p' ⊑p̂ (⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢𝓅 (⊑ᵖ-𝓁-𝓅' (≼-trans (≼-trans (⊢⊑ᵖ→≼ ⊑p) p≼p̂) ≼p)))
... | ⊢𝓅
  = _ , ⨾c-p-⋆ , ⊑-p-p (≼-trans p̂≼p (≼-trans p≼p̂ ≼p)) p̂'≼p' ⊑p̂ (⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢𝓅 (⊑ᵖ-𝓅-𝓅' (≼-trans (≼-trans (⊢⊑ᵖ→≼ ⊑p) p≼p̂) ≼p)))
gg-coe (⊑-c-⋆ (t-cp p̂≼p ⊢p̂ _)) (⊑-p-p ≼p p̂'≼p' ⊑p̂ ⊑p) m@(⨾c-p-p p≼p̂)
  with ⊢p̂
... | ⊢𝓁
  = _ , ⨾c-⋆-p , ⊑-p-p (≼-trans p̂≼p (≼-trans p≼p̂ ≼p)) p̂'≼p' (⊢-⊑-rᵖ-⊑ᵍ ⊢𝓁 ⊢𝓅 (⊑-rᵖ-𝓁-𝓅' (≼-trans p̂≼p (≼-trans p≼p̂ (⊢⊑-rᵖ→≼ ⊑p̂))))) ⊑p
... | ⊢𝓅
  = _ , ⨾c-⋆-p , ⊑-p-p (≼-trans p̂≼p (≼-trans p≼p̂ ≼p)) p̂'≼p' (⊢-⊑-rᵖ-⊑ᵍ ⊢𝓅 ⊢𝓅 (⊑-rᵖ-𝓅-𝓅' (≼-trans p̂≼p (≼-trans p≼p̂ (⊢⊑-rᵖ→≼ ⊑p̂))))) ⊑p
gg-coe (⊑-p-p p̂≼p p̂'≼p' ⊑p̂ ⊑p) (⊑-p-p p̂≼'p p̂'≼'p' ⊑'p̂ ⊑'p) m@(⨾c-p-p p≼p̂)
  = _ , ⨾c-p-p (≼-trans (⊢⊑ᵖ→≼ ⊑p) (≼-trans p≼p̂ (⊢⊑-rᵖ→≼ ⊑'p̂))) , ⊑-p-p (≼-trans (≼-trans p̂≼p (≼-trans p≼p̂ (≼-trans (⊢⊑-rᵖ→≼ ⊑'p̂) p̂'≼'p'))) (⊢⊑ᵖ→≼ ⊑'p)) (≼-trans p̂'≼p' (≼-trans (⊢⊑ᵖ→≼ ⊑p) (≼-trans (≼-trans p≼p̂ (⊢⊑-rᵖ→≼ ⊑'p̂)) p̂'≼'p'))) ⊑p̂ ⊑'p
gg-coe (⊑-c-⋆ (t-cp _ ⊢p̂ _)) (⊑-c-⋆ (t-cp _ _ ⊢p)) (⨾c-p-p-blame ne ⊢p')
  rewrite ⊢p-det ⊢p ⊢p' = _ , ⨾c-⋆-⋆ , ⊑-c-⋆ (t-cb ⊢p̂)
gg-coe cc cc' m@(⨾c-p-p-blame ne ⊢p)
  with ⊑ᶜ→⊢c cc | ⊑ᶜ→⊢c cc'
... | ⊢c₁ , ⊢c₁' | ⊢c₂ , ⊢c₂'
  with merge-progress ⊢c₁ ⊢c₂ | merge-progress ⊢c₁' ⊢c₂'
... | _ , mg , ⊢c₃ | _ , mg' , ⊢c₃'
  with ⨾c-det m mg | ⊢c₁ | ⊢c₂
... | refl | t-cp _ ⊢p̂ _ | t-cp _ _ ⊢p'
  rewrite ⊢p-det ⊢p ⊢p' = _ , mg' , ⊑-b-c ⊢p̂ ⊢c₃' (proj₁ (⊑ᶜ→⊑ᵍ cc)) (proj₂ (⊑ᶜ→⊑ᵍ cc'))

gg-cast-coe-1
  : ∀ {p₁ p₁' p₂ c c' g₁ g₂ g₁' g₂'}
  → ⊢ p₁ ⊑ᵖ p₁' ⦂ g₁ ⊑ᵍ g₁'
  → ⊢ c ⊑ᶜ c' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
  → p₁ 〈 c 〉c⇒ p₂
  ----------------------------------------------------------
  → ∃[ p₂' ] p₁' 〈 c' 〉c⇒ p₂' × ⊢ p₂ ⊑ᵖ p₂' ⦂ g₂ ⊑ᵍ g₂'
gg-cast-coe-1 (⊢-⊑ᵖ-⊑ᵍ _ ⊢𝓅 p'≼p) (⊑-c-⋆ t-c⋆) 〈〉c⇒-⋆ = _ , 〈〉c⇒-⋆ , ⊢-⊑ᵖ-⊑ᵍ ⊢𝓅 ⊢𝓅 (⊑ᵖ-𝓅-𝓅' (⊑ᵖ→≼ p'≼p))
gg-cast-coe-1 (⊢-⊑ᵖ-⊑ᵍ _ ⊢𝓅 ⊑p) (⊑-c-⋆ (t-cp p̂≼p _ ⊢p)) (〈〉c⇒-p-p p≼p̂')
  with ⊢p
... | ⊢𝓁
  = _ , 〈〉c⇒-⋆ , ⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢𝓅 (⊑ᵖ-𝓁-𝓅' (≼-trans (⊑ᵖ→≼ ⊑p) (≼-trans p≼p̂' p̂≼p)))
... | ⊢𝓅
  = _ , 〈〉c⇒-⋆ , ⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢𝓅 (⊑ᵖ-𝓅-𝓅' (≼-trans (⊑ᵖ→≼ ⊑p) (≼-trans p≼p̂' p̂≼p)))
gg-cast-coe-1 (⊢-⊑ᵖ-⊑ᵍ _ _ ⊑p) (⊑-p-p _ _ ⊑p̂ ⊑p') (〈〉c⇒-p-p p≼p̂')
  = _ , 〈〉c⇒-p-p (≼-trans (⊑ᵖ→≼ ⊑p) (≼-trans p≼p̂' (⊢⊑-rᵖ→≼ ⊑p̂))) , ⊑p'

gg-cast-coe-2
  : ∀ {p p' c c' g₁ g₂ g₁' g₂' P'}
  → ⊢ p ⊑ᵖ p' ⦂ g₁ ⊑ᵍ g₁'   
  → ⊢ c ⊑ᶜ c' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
  → p' 〈 c' 〉c⇒blame P'
  ----------------------------------------------------------
  → ∃[ P ] p 〈 c 〉c⇒blame P
gg-cast-coe-2 {p = p} ⊑p (⊑-b-c {p̂ = p'} _ _ _ _) (〈〉c⇒-p-b-blame _)
  with ≼-dec ⌊ p ⌋ ⌊ p' ⌋
... | yes le = _ , 〈〉c⇒-p-b-blame le
... | no ge = _ , 〈〉c⇒-p-b-blame-new ge
gg-cast-coe-2 {p = p} ⊑p (⊑-b-c {p̂ = p'} _ _ _ _) (〈〉c⇒-p-b-blame-new _)
  with ≼-dec ⌊ p ⌋ ⌊ p' ⌋
... | yes le = _ , 〈〉c⇒-p-b-blame le
... | no ge = _ , 〈〉c⇒-p-b-blame-new ge
gg-cast-coe-2 {p = p} ⊑p (⊑-b-c {p̂ = p'} _ _ _ _) (〈〉c⇒-p-p-blame _)
  with ≼-dec ⌊ p ⌋ ⌊ p' ⌋
... | yes le = _ , 〈〉c⇒-p-b-blame le
... | no ge = _ , 〈〉c⇒-p-b-blame-new ge
gg-cast-coe-2 ⊑p (⊑-p-p x₁ x₂ ⊑p̂ x₄) (〈〉c⇒-p-p-blame ¬≼p̂)
  = _ , 〈〉c⇒-p-p-blame λ le → ¬≼p̂ (≼-trans (⊢⊑ᵖ→≼ ⊑p) (≼-trans le (⊢⊑-rᵖ→≼ ⊑p̂)))

gg-cast-coe-3
  : ∀ {p₁ p₁' p₂' c c' g₁ g₂ g₁' g₂'}
  → ⊢ p₁ ⊑ᵖ p₁' ⦂ g₁ ⊑ᵍ g₁'
  → ⊢ c ⊑ᶜ c' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
  → p₁' 〈 c' 〉c⇒ p₂'
  ----------------------------------------------------------
  → ∃[ p₂ ] p₁ 〈 c 〉c⇒ p₂ × ⊢ p₂ ⊑ᵖ p₂' ⦂ g₂ ⊑ᵍ g₂'
  ⊎ ∃[ P ] p₁ 〈 c 〉c⇒blame P
gg-cast-coe-3 {p₁} ⊑p ⊑c p'⇒
  with ⊢p⇒p'-progress p₁ (proj₁ (⊑ᶜ→⊢c ⊑c))
... | inj₂ (_ , p⇒b) = inj₂ (_ , p⇒b)
... | inj₁ (_ , p⇒)
  with gg-cast-coe-1 ⊑p ⊑c p⇒
... | _ , p'⇒' , ⊑p'
  with p⇒p'-det p'⇒ p'⇒'
... | refl = inj₁ (_ , p⇒ , ⊑p')

gg-coe-𝐜
  : ∀ {𝐜₁ 𝐜₂ 𝐜₃ 𝐜₁' 𝐜₂' T₁ T₂ T₃ T₁' T₂' T₃'}
  → ⊢ 𝐜₁ ⊑𝐜 𝐜₁' ⦂ T₁ ⇒ T₂ ⊑ T₁' ⇒ T₂'
  → ⊢ 𝐜₂ ⊑𝐜 𝐜₂' ⦂ T₂ ⇒ T₃ ⊑ T₂' ⇒ T₃'
  → 𝐜₁ ⨾𝐜 𝐜₂ ⇒ 𝐜₃
  ---------------------------------------------------------------------
  → ∃[ 𝐜₃' ] 𝐜₁' ⨾𝐜 𝐜₂' ⇒ 𝐜₃' × ⊢ 𝐜₃ ⊑𝐜 𝐜₃' ⦂ T₁ ⇒ T₃ ⊑ T₁' ⇒ T₃'

gg-coe-C
  : ∀ {C₁ C₂ C₃ C₁' C₂' R₁ R₂ R₃ R₁' R₂' R₃'}
  → ⊢ C₁ ⊑C C₁' ⦂ R₁ ⇒ R₂ ⊑ R₁' ⇒ R₂'
  → ⊢ C₂ ⊑C C₂' ⦂ R₂ ⇒ R₃ ⊑ R₂' ⇒ R₃'
  → C₁ ⨾C C₂ ⇒ C₃
  ---------------------------------------------------------------------
  → ∃[ C₃' ] C₁' ⨾C C₂' ⇒ C₃' × ⊢ C₃ ⊑C C₃' ⦂ R₁ ⇒ R₃ ⊑ R₁' ⇒ R₃'

gg-coe-C ⊑-CUnit ⊑-CUnit ⨾C-Unit = _ , ⨾C-Unit , ⊑-CUnit
gg-coe-C ⊑-CBool ⊑-CBool ⨾C-Bool = _ , ⨾C-Bool , ⊑-CBool
gg-coe-C (⊑-CRef ⊑in ⊑out) (⊑-CRef ⊑in' ⊑out') (⨾C-Ref mg-in mg-out)
  with gg-coe-𝐜 ⊑in' ⊑in mg-in | gg-coe-𝐜 ⊑out ⊑out' mg-out
... | _ , mg-in' , ⊑in'' | _ , mg-out' , ⊑out''
  = _ , ⨾C-Ref mg-in' mg-out' , ⊑-CRef ⊑in'' ⊑out''
gg-coe-C (⊑-CLam ⊑arg ⊑c ⊑ret) (⊑-CLam ⊑arg' ⊑c' ⊑ret') (⨾C-Lam mg-arg mg-c mg-ret)
  with gg-coe-𝐜 ⊑arg' ⊑arg mg-arg | gg-coe ⊑c' ⊑c mg-c | gg-coe-𝐜 ⊑ret ⊑ret' mg-ret
... | _ , mg-arg' , ⊑arg'' | _ , mg-c' , ⊑c'' | _ , mg-ret' , ⊑ret''
  = _ , ⨾C-Lam mg-arg' mg-c' mg-ret' , ⊑-CLam ⊑arg'' ⊑c'' ⊑ret''

gg-coe-𝐜 (⊑-coe ⊑C ⊑c) (⊑-coe ⊑C' ⊑c') (⨾𝐜-coe mg-C mg-c)
  with gg-coe-C ⊑C ⊑C' mg-C | gg-coe ⊑c ⊑c' mg-c
... | _ , mg-C' , ⊑C'' | _ , mg-c' , ⊑c''
  = _ , ⨾𝐜-coe mg-C' mg-c' , ⊑-coe ⊑C'' ⊑c''


⊑-to-coe-g
  : ∀ {g₁ g₂ g₁' g₂'} {P P'}
  → (g₁≾g₂ : g₁ ≾ g₂)
  → (g₁'≾g₂' : g₁' ≾ g₂')
  → g₁ ⊑ᵍ g₁'
  → g₂ ⊑ᵍ g₂'
  ----------------------------------------------------------------------
  → ⊢ to-coe-g g₁≾g₂ P ⊑ᶜ to-coe-g g₁'≾g₂' P' ⦂ g₁ ⇒ g₂ ⊑ g₁' ⇒ g₂'
⊑-to-coe-g {g₁ = l x} ≾-⋆-r ≾-⋆-r ⊑ᵍ-⋆ ⊑ᵍ-⋆ = ⊑-c-⋆ (t-cp ≼-refl ⊢𝓁 ⊢𝓅)
⊑-to-coe-g {g₁ = ⋆} ≾-⋆-r ≾-⋆-r ⊑ᵍ-⋆ ⊑ᵍ-⋆ = ⊑-c-⋆ t-c⋆
⊑-to-coe-g ≾-⋆-r ≾-⋆-r ⊑ᵍ-l ⊑ᵍ-⋆ = ⊑-p-p ≼-refl ≼-refl (⊢-⊑-rᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑-rᵖ-𝓁) (⊢-⊑ᵖ-⊑ᵍ ⊢𝓅 ⊢𝓅 (⊑ᵖ-𝓅-𝓅' ≼-refl))
⊑-to-coe-g {g₁ = l x} ≾-⋆-r ≾-⋆-l ⊑ᵍ-⋆ ⊑ᵍ-⋆ = ⊑-c-⋆ (t-cp ≼-refl ⊢𝓁 ⊢𝓅)
⊑-to-coe-g {g₁ = ⋆} ≾-⋆-r ≾-⋆-l ⊑ᵍ-⋆ ⊑ᵍ-⋆ = ⊑-c-⋆ t-c⋆
⊑-to-coe-g {g₂ = l x} ≾-⋆-l ≾-⋆-r ⊑ᵍ-⋆ ⊑ᵍ-⋆ = ⊑-c-⋆ (t-cp ≼-refl ⊢𝓅 ⊢𝓁)
⊑-to-coe-g {g₂ = ⋆} ≾-⋆-l ≾-⋆-r ⊑ᵍ-⋆ ⊑ᵍ-⋆ = ⊑-c-⋆ t-c⋆
⊑-to-coe-g {g₂ = l x} ≾-⋆-l ≾-⋆-l ⊑ᵍ-⋆ ⊑ᵍ-⋆ = ⊑-c-⋆ (t-cp ≼-refl ⊢𝓅 ⊢𝓁)
⊑-to-coe-g {g₂ = ⋆} ≾-⋆-l ≾-⋆-l ⊑ᵍ-⋆ ⊑ᵍ-⋆ = ⊑-c-⋆ t-c⋆
⊑-to-coe-g ≾-⋆-l ≾-⋆-l ⊑ᵍ-⋆ ⊑ᵍ-l = ⊑-p-p ≼-refl ≼-refl (⊢-⊑-rᵖ-⊑ᵍ ⊢𝓅 ⊢𝓅 (⊑-rᵖ-𝓅-𝓅' ≼-refl)) (⊢-⊑ᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑ᵖ-𝓁)
⊑-to-coe-g (≾-l x) ≾-⋆-r ⊑ᵍ-⋆ ⊑ᵍ-⋆ = ⊑-c-⋆ (t-cp x ⊢𝓁 ⊢𝓁)
⊑-to-coe-g (≾-l x) ≾-⋆-r ⊑ᵍ-l ⊑ᵍ-⋆ = ⊑-p-p x ≼-refl (⊢-⊑-rᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑-rᵖ-𝓁) (⊢-⊑ᵖ-⊑ᵍ ⊢𝓁 ⊢𝓅 (⊑ᵖ-𝓁-𝓅' x))
⊑-to-coe-g (≾-l x) ≾-⋆-l ⊑ᵍ-⋆ ⊑ᵍ-⋆ = ⊑-c-⋆ (t-cp x ⊢𝓁 ⊢𝓁)
⊑-to-coe-g (≾-l x) ≾-⋆-l ⊑ᵍ-⋆ ⊑ᵍ-l = ⊑-p-p x ≼-refl (⊢-⊑-rᵖ-⊑ᵍ ⊢𝓁 ⊢𝓅 (⊑-rᵖ-𝓁-𝓅' x)) (⊢-⊑ᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑ᵖ-𝓁)    
⊑-to-coe-g (≾-l x) (≾-l x₁) ⊑ᵍ-l ⊑ᵍ-l = ⊑-p-p x x (⊢-⊑-rᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑-rᵖ-𝓁) (⊢-⊑ᵖ-⊑ᵍ ⊢𝓁 ⊢𝓁 ⊑ᵖ-𝓁)

⊑-to-coe-g-1
  : ∀ {g g' P P'}
  → g ⊑ᵍ g'
  ---------------------------------------------------------------
  → ⊢ to-coe-g-1 g P ⊑ᶜ to-coe-g-1 g' P' ⦂ g ⇒ g ⊑ g' ⇒ g'
⊑-to-coe-g-1 ⊑g = ⊑-to-coe-g ≾-refl ≾-refl ⊑g ⊑g

⊑-to-coe
  : ∀ {T₁ T₂ T₁' T₂'} {P P'}
  → (T₁≾T₂ : T₁ ≾ᵀ T₂)
  → (T₁'≾T₂' : T₁' ≾ᵀ T₂')
  → T₁ ⊑ᵀ T₁'
  → T₂ ⊑ᵀ T₂'
  ----------------------------------------------------------------------
  → ⊢ to-coe T₁≾T₂ P ⊑𝐜 to-coe T₁'≾T₂' P' ⦂ T₁ ⇒ T₂ ⊑ T₁' ⇒ T₂'
⊑-to-coe (≾ᵀ-Type ≾ᴿ-Bool ≾g) (≾ᵀ-Type ≾ᴿ-Bool ≾g') (⊑ᵀ-Type ⊑ᴿ-Bool ⊑g) (⊑ᵀ-Type ⊑ᴿ-Bool ⊑g')
  = ⊑-coe ⊑-CBool (⊑-to-coe-g ≾g ≾g' ⊑g ⊑g')
⊑-to-coe (≾ᵀ-Type ≾ᴿ-Unit ≾g) (≾ᵀ-Type ≾ᴿ-Unit ≾g') (⊑ᵀ-Type ⊑ᴿ-Unit ⊑g) (⊑ᵀ-Type ⊑ᴿ-Unit ⊑g')
  = ⊑-coe ⊑-CUnit (⊑-to-coe-g ≾g ≾g' ⊑g ⊑g')
⊑-to-coe (≾ᵀ-Type (≾ᴿ-Ref ≾T ≾S) ≾g) (≾ᵀ-Type (≾ᴿ-Ref ≾T' ≾S') ≾g') (⊑ᵀ-Type (⊑ᴿ-Ref ⊑T) ⊑g) (⊑ᵀ-Type (⊑ᴿ-Ref ⊑T') ⊑g')
  = ⊑-coe (⊑-CRef (⊑-to-coe ≾T ≾T' ⊑T' ⊑T) (⊑-to-coe ≾S ≾S' ⊑T ⊑T')) (⊑-to-coe-g ≾g ≾g' ⊑g ⊑g')
⊑-to-coe (≾ᵀ-Type (≾ᴿ-[]→ ≾T ≾gc ≾S) ≾g) (≾ᵀ-Type (≾ᴿ-[]→ ≾T' ≾gc' ≾S') ≾g') (⊑ᵀ-Type (⊑ᴿ-[]→ ⊑T ⊑gc ⊑S) ⊑g) (⊑ᵀ-Type (⊑ᴿ-[]→ ⊑T' ⊑gc' ⊑S') ⊑g')
  = ⊑-coe (⊑-CLam (⊑-to-coe ≾T ≾T' ⊑T' ⊑T) (⊑-to-coe-g ≾gc ≾gc' ⊑gc' ⊑gc) (⊑-to-coe ≾S ≾S' ⊑S ⊑S')) (⊑-to-coe-g ≾g ≾g' ⊑g ⊑g')

⊑-to-coe-1
  : ∀ {T T' P P'}
  → T ⊑ᵀ T'
  ---------------------------------------------------------
  → ⊢ to-coe-1 T P ⊑𝐜 to-coe-1 T' P' ⦂ T ⇒ T ⊑ T' ⇒ T'
⊑-to-coe-1 ⊑T = ⊑-to-coe ≾ᵀ-refl ≾ᵀ-refl ⊑T ⊑T   