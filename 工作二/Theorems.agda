open import Label.SecurityLattice
open import Common

module Theorems {{𝓛 : Lattice}} where

open import Label.Theorems
open import Coercion.Theorems
open import CastCalculus.Theorems
open import Noninterference.Theorems
open import GradualGuarantee.Theorems
open import Surface.Theorems

-- Noninterference with Gradual Reference
open import GradualReference.Surface.Noninterference
