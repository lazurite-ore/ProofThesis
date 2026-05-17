# ProofGradualSecurityPartialLabel


[Agda](https://github.com/agda/agda) Version 2.7.0.1

[Agda standard library](https://github.com/agda/agda-stdlib) Version 2.2

run `agda --safe Theorems.agda` to check all proofs


## Theorems

[Label/Theorems.agda](Label/Theorems.agda)

* flow-safety-for-security-labels

* static-gradual-guarantee-for-security-labels

* dynamic-gradual-guarantee-for-security-labels

* type-based-classification-for-security-labels



[Coercion/Theorems.agda](Coercion/Theorems.agda)

* preservation-of-casting-for-coercion-labels

* cast-preservation-for-coercion-composition

* associative-property-of-coercion-composition

* dynamic-gradual-guarantee-for-coercion-composition

* flow-safety-for-coercion-labels

* dynamic-gradual-guarantee-for-coercion-labels

* type-based-classification-for-coercion-labels



[CastCalculus/Theorems.agda](CastCalculus/Theorems.agda)

* preservation



[Noninterference/Theorems.agda](Noninterference/Theorems.agda)

* properties-of-heap-observed-eqivalence

* simulation-under-high-PC-labels

* termination-insensitive-noninterference


[GradualGuarantee/Theorems.agda](GradualGuarantee/Theorems.agda)

* typing-context-precision

* heap-context-precision

* heap-precision

* dynamic-gradual-guarantee



[Surface/Theorems.agda](Surface/Theorems.agda)

* compilation-preserves-types

* compile-preserve-precision

* surface-noninterference

* surface-static-gradual-guarantee

* surface-dynamic-gradual-guarantee

[GradualReference/Surface/Noninterference.agda](GradualReference/Surface/Noninterference.agda)

* termination-insensitive-noninterference (with gradual references)
