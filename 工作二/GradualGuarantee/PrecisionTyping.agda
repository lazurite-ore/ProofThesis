open import Data.Nat using (ℕ; suc)
open import Data.Bool renaming (Bool to 𝔹)
open import Data.Vec
open import Data.Fin using (Fin; punchOut) renaming (zero to fzero; suc to fsuc; _≟_ to _≟ᶠ_)
open import Data.List using (List)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Bool.Base renaming (Bool to 𝔹; _∨_ to _∨𝔹_; _∧_ to _∧𝔹_)
open import Function using (case_of_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Common

open import Label.SecurityLattice

module GradualGuarantee.PrecisionTyping {{ 𝓛 : Lattice }} where

open import Label.PLabel
open import Label.Precision
open import Type.Type
open import Type.Precision
open import Type.Context
open import Type.ContextPrecision
open import Coercion.Coercion
open import Coercion.Precision
open import CastCalculus.Syntax
open import CastCalculus.SemanticAux
open import CastCalculus.Substitution
open import CastCalculus.Typing
open import GradualGuarantee.HeapContextPrecision
open import GradualGuarantee.Precision

private
  variable n : ℕ

⊑v→⊢v
  : ∀ {Γ Γ' : Context n} {Σ Σ' v v' T T'}
  → Γ ⊑ᴳ Γ'
  → Σ ⊑ˢ Σ'
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'
  -------------------------------------------------
  → Γ ⨾ Σ ⨾ l ⊥ ⊢ tm-val v ⦂ T × Γ' ⨾ Σ' ⨾ l ⊥ ⊢ tm-val v' ⦂ T' × T ⊑ᵀ T'

⊑t→⊢t
  : ∀ {Γ Γ' : Context n} {Σ Σ' t t' T T' gc gc'}
  → Γ ⊑ᴳ Γ'
  → Σ ⊑ˢ Σ'
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ T ⊑ T'
  -------------------------------------------------------------
  → Γ ⨾ Σ ⨾ gc ⊢ t ⦂ T × Γ' ⨾ Σ' ⨾ gc' ⊢ t' ⦂ T' × T ⊑ᵀ T'

⊑v→⊢v Γ⊑Γ' Σ⊑Σ' (⊑ᵛ-value ⊑ʳ-unit (⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢p' p⊑p')) = t-unit ⊢p , t-unit ⊢p' , ⊑ᵀ-Type ⊑ᴿ-Unit (⊢⊑ᵖ→⊑ᵍ (⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢p' p⊑p'))
⊑v→⊢v Γ⊑Γ' Σ⊑Σ' (⊑ᵛ-value ⊑ʳ-bool (⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢p' p⊑p')) = t-bool ⊢p , t-bool ⊢p' , ⊑ᵀ-Type ⊑ᴿ-Bool (⊢⊑ᵖ→⊑ᵍ (⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢p' p⊑p'))
⊑v→⊢v Γ⊑Γ' Σ⊑Σ' (⊑ᵛ-value (⊑ʳ-ptr o∈Σ o∈Σ' ⊑in ⊑out) ⊢p⊑p'@(⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢p' p⊑p'))
  = let ⊢in , ⊢in' = ⊑𝐜→⊢𝐜 ⊑in in
    let ⊢out , ⊢out' = ⊑𝐜→⊢𝐜 ⊑out in
    t-ptr o∈Σ ⊢in ⊢out ⊢p , t-ptr o∈Σ' ⊢in' ⊢out' ⊢p' , ⊑ᵀ-Type (⊑ᴿ-Ref (proj₂ (⊑𝐜→⊑ᵀ ⊑out))) (⊢⊑ᵖ→⊑ᵍ ⊢p⊑p')
⊑v→⊢v Γ⊑Γ' Σ⊑Σ' (⊑ᵛ-value (⊑ʳ-lam ⊑c t⊑t' ⊑arg ⊑ret) ⊢p⊑p'@(⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢p' p⊑p'))
  = let ⊢arg , ⊢arg' = ⊑𝐜→⊢𝐜 ⊑arg in
    let ⊢c , ⊢c' = ⊑ᶜ→⊢c ⊑c in
    let ⊢ret , ⊢ret' = ⊑𝐜→⊢𝐜 ⊑ret in
    let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t (⊑ᴳ-extend Γ⊑Γ' (proj₂ (⊑𝐜→⊑ᵀ ⊑arg))) Σ⊑Σ' t⊑t' in
      t-lam ⊢t ⊢arg ⊢c ⊢ret ⊢p
    , t-lam ⊢t' ⊢arg' ⊢c' ⊢ret' ⊢p'
    , ⊑ᵀ-Type (⊑ᴿ-[]→ (proj₁ (⊑𝐜→⊑ᵀ ⊑arg)) (proj₁ (⊑ᶜ→⊑ᵍ ⊑c)) (proj₂ (⊑𝐜→⊑ᵀ ⊑ret))) (⊢⊑ᵖ→⊑ᵍ ⊢p⊑p')

⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-var x∈Γ x∈Γ') =
    t-var x∈Γ , t-var x∈Γ' ,
    let T₁ , x∈Γ'₁ , T⊑T' = ⊑ᴳ-apply Γ⊑Γ' x∈Γ
    in case ∈Γ-same x∈Γ' x∈Γ'₁ of λ { refl → T⊑T' }
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-val v⊑v') =
    let ⊢v , ⊢v' , T⊑T' = ⊑v→⊢v Γ⊑Γ' Σ⊑Σ' v⊑v'
    in ⊢value-any-gc ⊢v , ⊢value-any-gc ⊢v' , T⊑T'
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-app t⊑t' s⊑s')
  = let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' t⊑t' in
    let ⊢s , ⊢s' , S⊑S' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' s⊑s'
    in t-app ⊢t ⊢s , t-app ⊢t' ⊢s' , (case T⊑T' of λ { (⊑ᵀ-Type (⊑ᴿ-[]→ _ _ T⊑T') g⊑g') → joinTG-⊑ T⊑T' g⊑g' })
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-binary t⊑t' s⊑s')
  = let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' t⊑t' in
    let ⊢s , ⊢s' , S⊑S' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' s⊑s'
    in t-binary ⊢t ⊢s , t-binary ⊢t' ⊢s' , (case T⊑T' , S⊑S' of λ { (⊑ᵀ-Type _ g⊑g' , ⊑ᵀ-Type _ g₁⊑g₁') → ⊑ᵀ-Type ⊑ᴿ-Bool (⊑ᵍ-̃⋎ g⊑g' g₁⊑g₁') })
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-if t⊑t' s₁⊑s₁' s₂⊑s₂')
  = let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' t⊑t' in
    let ⊢s₁ , ⊢s₁' , S⊑S' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' s₁⊑s₁' in
    let ⊢s₂ , ⊢s₂' , S⊑S' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' s₂⊑s₂'
    in t-if ⊢t ⊢s₁ ⊢s₂ , t-if ⊢t' ⊢s₁' ⊢s₂' , (case T⊑T' of λ { (⊑ᵀ-Type _ g⊑g') → joinTG-⊑ S⊑S' g⊑g' })
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-assign t⊑t' s⊑s' gc≾ g≾ gc≾' g≾')
  = let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' t⊑t' in
    let ⊢s , ⊢s' , S⊑S' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' s⊑s'
    in t-assign ⊢t ⊢s gc≾ g≾ , t-assign ⊢t' ⊢s' gc≾' g≾' , ⊑ᵀ-Type ⊑ᴿ-Unit ⊑ᵍ-l
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-ref t⊑t' gc≾ℓ gc'≾ℓ)
  = let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' t⊑t'
    in t-ref ⊢t gc≾ℓ , t-ref ⊢t' gc'≾ℓ , ⊑ᵀ-Type (⊑ᴿ-Ref T⊑T') ⊑ᵍ-l
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-deref t⊑t') 
  = let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' t⊑t'
    in t-deref ⊢t , t-deref ⊢t' , (case T⊑T' of λ { (⊑ᵀ-Type (⊑ᴿ-Ref T⊑T') g⊑g') → joinTG-⊑ T⊑T' g⊑g' })
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-cast t⊑t' ⊑𝐜)
  = let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' t⊑t' in
    let ⊢𝐜 , ⊢𝐜' = ⊑𝐜→⊢𝐜 ⊑𝐜
    in t-cast ⊢t ⊢𝐜 , t-cast ⊢t' ⊢𝐜' , proj₂ (⊑𝐜→⊑ᵀ ⊑𝐜)
-- ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-cast-pc t⊑t' ⊑c)
--   = let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' t⊑t' in
--     let ⊢c , ⊢c' = ⊑ᶜ→⊢c ⊑c
--     in t-cast-pc ⊢t ⊢c , t-cast-pc ⊢t' ⊢c' , T⊑T'
⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-let t⊑t' s⊑s')
  = let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' t⊑t' in
    let ⊢s , ⊢s' , S⊑S' = ⊑t→⊢t (⊑ᴳ-extend Γ⊑Γ' T⊑T') Σ⊑Σ' s⊑s'
    in t-let ⊢t ⊢s , t-let ⊢t' ⊢s' , S⊑S'
-- ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-prot t⊑t' (⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢p' p⊑p'))
--   = let ⊢t , ⊢t' , T⊑T' = ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' t⊑t' in
--     t-prot ⊢p ⊢t , t-prot ⊢p' ⊢t' , joinTG-⊑ T⊑T' (⊢⊑ᵖ→⊑ᵍ (⊢-⊑ᵖ-⊑ᵍ ⊢p ⊢p' p⊑p'))
-- ⊑t→⊢t Γ⊑Γ' Σ⊑Σ' (⊑'-error  ⊢t' T⊑T')
--   = t-error , ⊢t' , T⊑T'

⊑ʳ-weakening
  : ∀ {Γ Γ' : Context n} {Σ Σ' r r' T T'} {S S'} {x}
  → S ⊑ᵀ S'
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ r ⊑ʳ r' ⦂ T ⊑ T'
  -----------------------------------------------
  → liftΓ Γ x S ⨾ liftΓ Γ' x S' ∣ Σ ⨾ Σ' ⊢ liftRawValue r x ⊑ʳ liftRawValue r' x ⦂ T ⊑ T'

⊑ᵛ-weakening
  : ∀ {Γ Γ' : Context n} {Σ Σ' v v' T T'} {S S'} {x}
  → S ⊑ᵀ S'
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ v ⊑ᵛ v' ⦂ T ⊑ T'
  -----------------------------------------------
  → liftΓ Γ x S ⨾ liftΓ Γ' x S' ∣ Σ ⨾ Σ' ⊢ liftValue v x ⊑ᵛ liftValue v' x ⦂ T ⊑ T'

⊑-weakening
  : ∀ {Γ Γ' : Context n} {Σ Σ' gc gc' t t' T T'} {S S'} {x}
  → S ⊑ᵀ S'
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ T ⊑ T'
  --------------------------------------------------------------------------
  → liftΓ Γ x S ⨾ liftΓ Γ' x S' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ lift t x ⊑ lift t' x ⦂ T ⊑ T'

⊑ʳ-weakening S⊑S' ⊑ʳ-unit = ⊑ʳ-unit
⊑ʳ-weakening S⊑S' ⊑ʳ-bool = ⊑ʳ-bool
⊑ʳ-weakening S⊑S' (⊑ʳ-ptr x x₁ x₂ x₃) = ⊑ʳ-ptr x x₁ x₂ x₃
⊑ʳ-weakening S⊑S' (⊑ʳ-lam x x₁ x₂ x₃) = ⊑ʳ-lam x (⊑-weakening S⊑S' x₁) x₂ x₃

⊑ᵛ-weakening S⊑S' (⊑ᵛ-value r⊑r' ⊢p⊑p') = ⊑ᵛ-value (⊑ʳ-weakening S⊑S' r⊑r') ⊢p⊑p'

⊑-weakening S⊑S' (⊑'-var x∈Γ x∈Γ') = ⊑'-var (⊢weakening-var x∈Γ) (⊢weakening-var x∈Γ')
⊑-weakening S⊑S' (⊑'-val v⊑v') = ⊑'-val (⊑ᵛ-weakening S⊑S' v⊑v')
⊑-weakening S⊑S' (⊑'-app t⊑t' s⊑s') = ⊑'-app (⊑-weakening S⊑S' t⊑t') (⊑-weakening S⊑S' s⊑s')
⊑-weakening S⊑S' (⊑'-binary t⊑t' s⊑s') = ⊑'-binary (⊑-weakening S⊑S' t⊑t') (⊑-weakening S⊑S' s⊑s')
⊑-weakening S⊑S' (⊑'-if t⊑t' s₁⊑s₁' s₂⊑s₂') = ⊑'-if  (⊑-weakening S⊑S' t⊑t') (⊑-weakening S⊑S' s₁⊑s₁') (⊑-weakening S⊑S' s₂⊑s₂') 
⊑-weakening S⊑S' (⊑'-assign t⊑t' s⊑s' gc≾ g≾ gc≾' g≾') = ⊑'-assign (⊑-weakening S⊑S' t⊑t') (⊑-weakening S⊑S' s⊑s') gc≾ g≾ gc≾' g≾'
⊑-weakening S⊑S' (⊑'-ref t⊑t' gc≾ gc'≾) = ⊑'-ref (⊑-weakening S⊑S' t⊑t') gc≾ gc'≾
⊑-weakening S⊑S' (⊑'-deref t⊑t') = ⊑'-deref (⊑-weakening S⊑S' t⊑t') 
⊑-weakening S⊑S' (⊑'-cast t⊑t' ⊑𝐜) = ⊑'-cast (⊑-weakening S⊑S' t⊑t') ⊑𝐜
-- ⊑-weakening S⊑S' (⊑'-cast-pc t⊑t' ⊑c) = ⊑'-cast-pc (⊑-weakening S⊑S' t⊑t') ⊑c
⊑-weakening S⊑S' (⊑'-let t⊑t' s⊑s') = ⊑'-let (⊑-weakening S⊑S' t⊑t') (⊑-weakening S⊑S' s⊑s')
-- ⊑-weakening S⊑S' (⊑'-prot t⊑t' ⊢p⊑p') = ⊑'-prot (⊑-weakening S⊑S' t⊑t') ⊢p⊑p'

⊑-subst
  : ∀ {Γ Γ' : Context n} {Σ Σ' t t' s s' T T' S S' gc gc' x}
  → Γ ⊑ᴳ Γ'
  → Σ ⊑ˢ Σ'
  → liftΓ Γ x S ⨾ liftΓ Γ' x S' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t ⊑ t' ⦂ T ⊑ T'
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ⊢ s ⊑ᵛ s' ⦂ S ⊑ S'
  ------------------------------------------------------------------------------------
  → Γ ⨾ Γ' ∣ Σ ⨾ Σ' ∣ gc ⨾ gc' ⊢ t [ x ≔ tm-val s ] ⊑ t' [ x ≔ tm-val s' ] ⦂ T ⊑ T'
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-val (⊑ᵛ-value ⊑ʳ-unit ⊢p⊑p')) s⊑s' = ⊑'-val (⊑ᵛ-value ⊑ʳ-unit ⊢p⊑p')
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-val (⊑ᵛ-value ⊑ʳ-bool ⊢p⊑p')) s⊑s' = ⊑'-val (⊑ᵛ-value ⊑ʳ-bool ⊢p⊑p')
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-val (⊑ᵛ-value (⊑ʳ-ptr x x₁ x₂ x₃) ⊢p⊑p')) s⊑s'
  = ⊑'-val (⊑ᵛ-value (⊑ʳ-ptr x x₁ x₂ x₃) ⊢p⊑p')
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-val (⊑ᵛ-value (⊑ʳ-lam x x₁ x₂ x₃) ⊢p⊑p')) s⊑s'
  = ⊑'-val (⊑ᵛ-value (⊑ʳ-lam x (⊑-subst (⊑ᴳ-extend Γ⊑Γ' (proj₂ (⊑𝐜→⊑ᵀ x₂))) Σ⊑Σ' x₁ (⊑ᵛ-weakening (proj₂ (⊑𝐜→⊑ᵀ x₂)) s⊑s')) x₂ x₃) ⊢p⊑p') -- ⊑'-val (⊑ᵛ-value (⊑ʳ-lam x x₁ (⊑-subst (⊑ᴳ-extend Γ⊑Γ' x₁) Σ⊑Σ' x₂ (⊑ᵛ-weakening x₁ s⊑s'))) ⊢p⊑p')
⊑-subst {x = fzero} Γ⊑Γ' Σ⊑Σ' (⊑'-var here here) s⊑s' = ⊑'-val s⊑s'
⊑-subst {x = fzero} Γ⊑Γ' Σ⊑Σ' (⊑'-var (there x) (there x')) s⊑s' = ⊑'-var x x'
⊑-subst {Γ = T ∷ Γ} {Γ' = T' ∷ Γ'} {x = fsuc x} Γ⊑Γ' Σ⊑Σ' (⊑'-var here here) s⊑s' = ⊑'-var here here
⊑-subst {Γ = T ∷ Γ} {Γ' = T' ∷ Γ'} {x = fsuc x} Γ⊑Γ' Σ⊑Σ' (⊑'-var {x = fsuc y} (there y∈Γ) (there y∈Γ')) s⊑s'
  with x ≟ᶠ y
... | yes refl rewrite ∋-lift-refl y∈Γ | ∋-lift-refl y∈Γ' = ⊑'-val s⊑s'
... | no x̸≡y = ⊑'-var (there (subst-neq x y y∈Γ _)) (there (subst-neq x y y∈Γ' _))
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-app t⊑t' s⊑s') v⊑ = ⊑'-app (⊑-subst Γ⊑Γ' Σ⊑Σ' t⊑t' v⊑) (⊑-subst Γ⊑Γ' Σ⊑Σ' s⊑s' v⊑)
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-binary t⊑t' s⊑s') v⊑ = ⊑'-binary (⊑-subst Γ⊑Γ' Σ⊑Σ' t⊑t' v⊑) (⊑-subst Γ⊑Γ' Σ⊑Σ' s⊑s' v⊑)
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-if t⊑t' s₁⊑s₁' s₂⊑s₂') v⊑ = ⊑'-if (⊑-subst Γ⊑Γ' Σ⊑Σ' t⊑t' v⊑) (⊑-subst Γ⊑Γ' Σ⊑Σ' s₁⊑s₁' v⊑) (⊑-subst Γ⊑Γ' Σ⊑Σ' s₂⊑s₂' v⊑)
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-assign t⊑t' s⊑s' gc≾ g≾ gc≾' g≾') v⊑ = ⊑'-assign (⊑-subst Γ⊑Γ' Σ⊑Σ' t⊑t' v⊑) (⊑-subst Γ⊑Γ' Σ⊑Σ' s⊑s' v⊑) gc≾ g≾ gc≾' g≾'
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-ref t⊑t' gc≾ gc'≾) v⊑ = ⊑'-ref (⊑-subst Γ⊑Γ' Σ⊑Σ' t⊑t' v⊑) gc≾ gc'≾
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-deref t⊑t') v⊑ = ⊑'-deref (⊑-subst Γ⊑Γ' Σ⊑Σ' t⊑t' v⊑)
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-cast t⊑t' ⊑𝐜) v⊑ = ⊑'-cast (⊑-subst Γ⊑Γ' Σ⊑Σ' t⊑t' v⊑) ⊑𝐜
-- ⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-cast-pc t⊑t' ⊑c) v⊑ = ⊑'-cast-pc (⊑-subst Γ⊑Γ' Σ⊑Σ' t⊑t' v⊑) ⊑c
⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-let t⊑t' s⊑s') v⊑
  with ⊑v→⊢v Γ⊑Γ' Σ⊑Σ' v⊑
... | _ , _ , S⊑S'
  with ⊑t→⊢t (⊑ᴳ-lift Γ⊑Γ' S⊑S') Σ⊑Σ' t⊑t'
... | _ , _ , T⊑T'
  = ⊑'-let (⊑-subst Γ⊑Γ' Σ⊑Σ' t⊑t' v⊑) (⊑-subst (⊑ᴳ-extend Γ⊑Γ' T⊑T') Σ⊑Σ' s⊑s' (⊑ᵛ-weakening T⊑T' v⊑))
-- ⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-prot t⊑t' ⊢p⊑p') v⊑ = ⊑'-prot (⊑-subst Γ⊑Γ' Σ⊑Σ' t⊑t' v⊑) ⊢p⊑p'
-- ⊑-subst Γ⊑Γ' Σ⊑Σ' (⊑'-error ⊢t' T⊑T') v⊑ = ⊑'-error (⊢subst-preserv ⊢t' (⊢value-any-gc (proj₁ (proj₂ (⊑v→⊢v Γ⊑Γ' Σ⊑Σ' v⊑))))) T⊑T'