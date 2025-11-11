module Type.SemanticsUnsafe where

open import Data.Empty
open import Data.Unit
open import Data.Sum
open import Data.Product
open import Data.Nat
open import Data.Fin

open import Type.BaseEasy


mutual
  ⟦_⟧ : ∀ {n} → Ty n → Context n → Set
  ⟦ `0` ⟧ Γ = ⊥
  ⟦ `1` ⟧ Γ = ⊤
  ⟦ l `+` r ⟧ Γ = ⟦ l ⟧ Γ ⊎ ⟦ r ⟧ Γ
  ⟦ l `×` r ⟧ Γ = ⟦ l ⟧ Γ × ⟦ r ⟧ Γ
  ⟦ `μ` ty ⟧ Γ = ⟦ ty ⟧ (Γ -, (`μ` ty))
  ⟦ `ν` ty ⟧ Γ = ⟦ ty ⟧ (Γ -, (`ν` ty))
  ⟦ `var` x ⟧ Γ = ⟦lookup⟧ Γ x

  ⟦lookup⟧ : ∀ {n} → Context n → Fin n → Set
  ⟦lookup⟧ (Γ -, ty) zero = ⟦ ty ⟧ Γ
  ⟦lookup⟧ (Γ -, ty) (suc x) = ⟦lookup⟧ Γ x
