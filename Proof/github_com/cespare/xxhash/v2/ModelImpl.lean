/-
A GooseLang program computing `EtcdGrove.xxhash.sum64` (the model of `xxhash.Sum64`,
`Model.lean`), proved: a **witness**, not a translation of xxhash's code and not trusted. Opaque
bodies whose specs promise a descriptor ID `prometheus.descId n` (#94) use it to show that a
body meeting their spec exists, so it must compute the hash at run time.

The vals below are Goose's translation (Perennial's pinned translator, 2026-12-15) of this Go
code, with each call `F(...)` of a function of the same file replaced by the val `FImpl` (the vals
are not package functions, so they need no `FuncUnfold` assumption):

```go
func rol(x uint64, k uint64) uint64 { return x<<k | x>>(64-k) }

func u64(b string) uint64 { // little-endian, needs len(b) >= 8
	var acc uint64
	acc = acc<<8 | uint64(b[7])
	... // b[6], ..., b[1]
	acc = acc<<8 | uint64(b[0])
	return acc
}

func u32(b string) uint64 { /* the same with b[3], ..., b[0] */ }

func round(acc, input uint64) uint64 {
	return rol(acc+input*14029467366897019727, 31) * 11400714785074694791
}

func mergeRound(acc, val uint64) uint64 {
	return (acc^round(0, val))*11400714785074694791 + 9650029242287828579
}

func avalanche(h uint64) uint64 {
	h ^= h >> 33; h *= 14029467366897019727
	h ^= h >> 29; h *= 1609587929392839161
	h ^= h >> 32
	return h
}

func Sum64(b string) uint64 {
	n := len(b)
	var h uint64
	if n >= 32 {
		v1 := uint64(6983438078262162902) // prime1 + prime2
		v2 := uint64(14029467366897019727)
		v3 := uint64(0)
		v4 := uint64(7046029288634856825) // -prime1
		for len(b) >= 32 {
			v1 = round(v1, u64(b))
			v2 = round(v2, u64(b[8:]))
			v3 = round(v3, u64(b[16:]))
			v4 = round(v4, u64(b[24:]))
			b = b[32:]
		}
		h = rol(v1, 1) + rol(v2, 7) + rol(v3, 12) + rol(v4, 18)
		h = mergeRound(h, v1)
		h = mergeRound(h, v2)
		h = mergeRound(h, v3)
		h = mergeRound(h, v4)
	} else {
		h = 2870177450012600261
	}
	h += uint64(n)
	for len(b) >= 8 {
		h = rol(h^round(0, u64(b)), 27)*11400714785074694791 + 9650029242287828579
		b = b[8:]
	}
	if len(b) >= 4 {
		h = rol(h^(u32(b)*11400714785074694791), 23)*14029467366897019727 + 1609587929392839161
		b = b[4:]
	}
	for len(b) > 0 {
		h = rol(h^(uint64(b[0])*2870177450012600261), 11) * 11400714785074694791
		b = b[1:]
	}
	return avalanche(h)
}

func DescId(n string) uint64 { return Sum64(n + "\xff") }
```

(Run as Go, it gives `xxhash.Sum64String` on the test vectors of `Model.lean`.)
-/
module

public import Proof.github_com.cespare.xxhash.v2.Model
public import Perennial.Golang.Theory

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace xxhash

/-- Go's `rol` (the module docstring), translated. -/
def rolImpl [GooseExts] [GoGlobalContext] : val :=
  (LamV "x"
  (Lam "k"
  (Let "$res0" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (Seq (App (Val exceptionDo)
  (Let "k" (App (Val (GoInstruction (GoAlloc go.uint64))) (Var "k"))
  (Let "x" (App (Val (GoInstruction (GoAlloc go.uint64))) (Var "x"))
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "x")) (App (Val (GoInstruction (GoLoad go.uint64))) (Var "k")))) (App (Val (GoInstruction (GoOp GoShiftr go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "x")) (App (Val (GoInstruction (GoOp GoSub go.uint64))) (Pair (Val #(W64 64)) (App (Val (GoInstruction (GoLoad go.uint64))) (Var "k"))))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "$res0") (Var "$r0")))))))))
  (App (Val (GoInstruction (GoLoad go.uint64))) (Var "$res0"))))))

/-- Go's `u64` (the module docstring), translated. -/
def u64Impl [GooseExts] [GoGlobalContext] : val :=
  (LamV "b"
  (Let "$res0" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (Seq (App (Val exceptionDo)
  (Let "b" (App (Val (GoInstruction (GoAlloc go.string))) (Var "b"))
  (Let "acc" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 7)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 6)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 5)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 4)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 3)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 2)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 1)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 0)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc"))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "$res0") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0")))))))))
  (App (Val (GoInstruction (GoLoad go.uint64))) (Var "$res0")))))

/-- Go's `u32` (the module docstring), translated. -/
def u32Impl [GooseExts] [GoGlobalContext] : val :=
  (LamV "b"
  (Let "$res0" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (Seq (App (Val exceptionDo)
  (Let "b" (App (Val (GoInstruction (GoAlloc go.string))) (Var "b"))
  (Let "acc" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 3)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 2)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 1)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoOr go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoShiftl go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(8 : Int))))) (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 0)))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc"))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "$res0") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "acc") (Var "$r0")))))))))
  (App (Val (GoInstruction (GoLoad go.uint64))) (Var "$res0")))))

/-- Go's `round` (the module docstring), translated. -/
def roundImpl [GooseExts] [GoGlobalContext] : val :=
  (LamV "acc"
  (Lam "input"
  (Let "$res0" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (Seq (App (Val exceptionDo)
  (Let "input" (App (Val (GoInstruction (GoAlloc go.uint64))) (Var "input"))
  (Let "acc" (App (Val (GoInstruction (GoAlloc go.uint64))) (Var "acc"))
  (Let "$r0" (App (Val (GoInstruction (GoOp GoMul go.uint64))) (Pair (Let "$a0" (App (Val (GoInstruction (GoOp GoPlus go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (App (Val (GoInstruction (GoOp GoMul go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "input")) (Val #(W64 14029467366897019727))))))
  (Let "$a1" (Val #(W64 31))
  (App (App (Val rolImpl) (Var "$a0")) (Var "$a1")))) (Val #(W64 11400714785074694791))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "$res0") (Var "$r0")))))))))
  (App (Val (GoInstruction (GoLoad go.uint64))) (Var "$res0"))))))

/-- Go's `mergeRound` (the module docstring), translated. -/
def mergeRoundImpl [GooseExts] [GoGlobalContext] : val :=
  (LamV "acc"
  (Lam "val"
  (Let "$res0" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (Seq (App (Val exceptionDo)
  (Let "val" (App (Val (GoInstruction (GoAlloc go.uint64))) (Var "val"))
  (Let "acc" (App (Val (GoInstruction (GoAlloc go.uint64))) (Var "acc"))
  (Let "$r0" (App (Val (GoInstruction (GoOp GoPlus go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoMul go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoXor go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "acc")) (Let "$a0" (Val #(W64 0))
  (Let "$a1" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "val"))
  (App (App (Val roundImpl) (Var "$a0")) (Var "$a1")))))) (Val #(W64 11400714785074694791)))) (Val #(W64 9650029242287828579))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "$res0") (Var "$r0")))))))))
  (App (Val (GoInstruction (GoLoad go.uint64))) (Var "$res0"))))))

/-- Go's `avalanche` (the module docstring), translated. -/
def avalancheImpl [GooseExts] [GoGlobalContext] : val :=
  (LamV "h"
  (Let "$res0" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (Seq (App (Val exceptionDo)
  (Let "h" (App (Val (GoInstruction (GoAlloc go.uint64))) (Var "h"))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h"))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "$res0") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (App (Val (GoInstruction (GoOp GoXor go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (App (Val (GoInstruction (GoOp GoShiftr go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(32 : Int)))))))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (App (Val (GoInstruction (GoOp GoMul go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (Val #(W64 1609587929392839161))))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (App (Val (GoInstruction (GoOp GoXor go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (App (Val (GoInstruction (GoOp GoShiftr go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(29 : Int)))))))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (App (Val (GoInstruction (GoOp GoMul go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (Val #(W64 14029467366897019727))))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (App (Val (GoInstruction (GoOp GoXor go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (App (Val (GoInstruction (GoOp GoShiftr go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (App (Val (GoInstruction (Convert go.untypedInt go.uint64))) (Val #(33 : Int)))))))))))))
  (App (Val (GoInstruction (GoLoad go.uint64))) (Var "$res0")))))

/-- Go's `Sum64` (the module docstring), translated. -/
def sum64Impl [GooseExts] [GoGlobalContext] : val :=
  (LamV "b"
  (Let "$res0" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (Seq (App (Val exceptionDo)
  (Let "b" (App (Val (GoInstruction (GoAlloc go.string))) (Var "b"))
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$a0")))
  (Let "n" (App (Val (GoInstruction (GoAlloc go.int))) (App (Val (GoInstruction (GoZeroVal go.int))) (Val #())))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "h" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h"))
  (App (Val avalancheImpl) (Var "$a0")))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "$res0") (Var "$r0"))))))))
  (App (App (App (Val doFor) (Lam BAnon
  (App (Val (GoInstruction (GoOp GoGt go.int))) (Pair (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$a0"))) (Val #(W64 0)))))) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoMul go.uint64))) (Pair (Let "$a0" (App (Val (GoInstruction (GoOp GoXor go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (App (Val (GoInstruction (GoOp GoMul go.uint64))) (Pair (App (Val (GoInstruction (Convert go.byte go.uint64))) (App (Val (GoInstruction (Index go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "b")) (Val #(W64 0))))) (Val #(W64 2870177450012600261))))))
  (Let "$a1" (Val #(W64 11))
  (App (App (Val rolImpl) (Var "$a0")) (Var "$a1")))) (Val #(W64 11400714785074694791))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$s" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (Val (GoInstruction (Slice go.string))) (Pair (Pair (Var "$s") (Val #(W64 1))) (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$s")))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.string))) (Pair (Var "b") (Var "$r0")))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (Var "$r0"))))))))
  (Lam BAnon
  (Val #()))))))
  (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (App (Val (GoInstruction (GoOp GoGe go.int))) (Pair (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$a0"))) (Val #(W64 4)))))
  (Let "$r0" (App (Val (GoInstruction (GoOp GoPlus go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoMul go.uint64))) (Pair (Let "$a0" (App (Val (GoInstruction (GoOp GoXor go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (App (Val (GoInstruction (GoOp GoMul go.uint64))) (Pair (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (Val u32Impl) (Var "$a0"))) (Val #(W64 11400714785074694791))))))
  (Let "$a1" (Val #(W64 23))
  (App (App (Val rolImpl) (Var "$a0")) (Var "$a1")))) (Val #(W64 14029467366897019727)))) (Val #(W64 1609587929392839161))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$s" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (Val (GoInstruction (Slice go.string))) (Pair (Pair (Var "$s") (Val #(W64 4))) (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$s")))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.string))) (Pair (Var "b") (Var "$r0")))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (Var "$r0"))))))
  (App (Val doExecute)
  (Val #()))))))
  (App (App (App (Val doFor) (Lam BAnon
  (App (Val (GoInstruction (GoOp GoGe go.int))) (Pair (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$a0"))) (Val #(W64 8)))))) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoPlus go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoMul go.uint64))) (Pair (Let "$a0" (App (Val (GoInstruction (GoOp GoXor go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (Let "$a0" (Val #(W64 0))
  (Let "$a1" (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (Val u64Impl) (Var "$a0")))
  (App (App (Val roundImpl) (Var "$a0")) (Var "$a1"))))))
  (Let "$a1" (Val #(W64 27))
  (App (App (Val rolImpl) (Var "$a0")) (Var "$a1")))) (Val #(W64 11400714785074694791)))) (Val #(W64 9650029242287828579))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$s" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (Val (GoInstruction (Slice go.string))) (Pair (Pair (Var "$s") (Val #(W64 8))) (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$s")))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.string))) (Pair (Var "b") (Var "$r0")))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (Var "$r0"))))))))
  (Lam BAnon
  (Val #()))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (App (Val (GoInstruction (GoOp GoPlus go.uint64))) (Pair (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h")) (App (Val (GoInstruction (Convert go.int go.uint64))) (App (Val (GoInstruction (GoLoad go.int))) (Var "n")))))))))))
  (If (App (Val (GoInstruction (Convert go.untypedBool go.bool))) (App (Val (GoInstruction (GoOp GoGe go.int))) (Pair (App (Val (GoInstruction (GoLoad go.int))) (Var "n")) (Val #(W64 32)))))
  (Let "$r0" (Val #(W64 6983438078262162902))
  (Let "v1" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Val #(W64 14029467366897019727))
  (Let "v2" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Val #(W64 0))
  (Let "v3" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Val #(W64 7046029288634856825))
  (Let "v4" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (App (Val (GoInstruction (GoOp GoPlus go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoPlus go.uint64))) (Pair (App (Val (GoInstruction (GoOp GoPlus go.uint64))) (Pair (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v1"))
  (Let "$a1" (Val #(W64 1))
  (App (App (Val rolImpl) (Var "$a0")) (Var "$a1")))) (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v2"))
  (Let "$a1" (Val #(W64 7))
  (App (App (Val rolImpl) (Var "$a0")) (Var "$a1")))))) (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v3"))
  (Let "$a1" (Val #(W64 12))
  (App (App (Val rolImpl) (Var "$a0")) (Var "$a1")))))) (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v4"))
  (Let "$a1" (Val #(W64 18))
  (App (App (Val rolImpl) (Var "$a0")) (Var "$a1"))))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h"))
  (Let "$a1" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v1"))
  (App (App (Val mergeRoundImpl) (Var "$a0")) (Var "$a1"))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h"))
  (Let "$a1" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v2"))
  (App (App (Val mergeRoundImpl) (Var "$a0")) (Var "$a1"))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h"))
  (Let "$a1" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v3"))
  (App (App (Val mergeRoundImpl) (Var "$a0")) (Var "$a1"))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "h"))
  (Let "$a1" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v4"))
  (App (App (Val mergeRoundImpl) (Var "$a0")) (Var "$a1"))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (Var "$r0")))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (Var "$r0"))))))))
  (App (App (App (Val doFor) (Lam BAnon
  (App (Val (GoInstruction (GoOp GoGe go.int))) (Pair (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$a0"))) (Val #(W64 32)))))) (Lam BAnon
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v1"))
  (Let "$a1" (Let "$a0" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (Val u64Impl) (Var "$a0")))
  (App (App (Val roundImpl) (Var "$a0")) (Var "$a1"))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v2"))
  (Let "$a1" (Let "$a0" (Let "$s" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (Val (GoInstruction (Slice go.string))) (Pair (Pair (Var "$s") (Val #(W64 8))) (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$s")))))
  (App (Val u64Impl) (Var "$a0")))
  (App (App (Val roundImpl) (Var "$a0")) (Var "$a1"))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v3"))
  (Let "$a1" (Let "$a0" (Let "$s" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (Val (GoInstruction (Slice go.string))) (Pair (Pair (Var "$s") (Val #(W64 16))) (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$s")))))
  (App (Val u64Impl) (Var "$a0")))
  (App (App (Val roundImpl) (Var "$a0")) (Var "$a1"))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoLoad go.uint64))) (Var "v4"))
  (Let "$a1" (Let "$a0" (Let "$s" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (Val (GoInstruction (Slice go.string))) (Pair (Pair (Var "$s") (Val #(W64 24))) (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$s")))))
  (App (Val u64Impl) (Var "$a0")))
  (App (App (Val roundImpl) (Var "$a0")) (Var "$a1"))))
  (App (App (Val exceptionSeq) (Lam BAnon
  (Let "$r0" (Let "$s" (App (Val (GoInstruction (GoLoad go.string))) (Var "b"))
  (App (Val (GoInstruction (Slice go.string))) (Pair (Pair (Var "$s") (Val #(W64 32))) (App (App (Val (GoInstruction (FuncResolve go.len [go.string]))) (Val #())) (Var "$s")))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.string))) (Pair (Var "b") (Var "$r0")))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "v4") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "v3") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "v2") (Var "$r0"))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "v1") (Var "$r0"))))))))
  (Lam BAnon
  (Val #()))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "v4") (Var "$r0")))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "v3") (Var "$r0")))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "v2") (Var "$r0")))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "v1") (Var "$r0")))))))
  (Let "$r0" (Val #(W64 2870177450012600261))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "h") (Var "$r0"))))))))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.int))) (Pair (Var "n") (Var "$r0")))))))))
  (App (Val (GoInstruction (GoLoad go.uint64))) (Var "$res0")))))

/-- Go's `DescId` (the module docstring), translated. -/
def descIdImpl [GooseExts] [GoGlobalContext] : val :=
  (LamV "n"
  (Let "$res0" (App (Val (GoInstruction (GoAlloc go.uint64))) (App (Val (GoInstruction (GoZeroVal go.uint64))) (Val #())))
  (Seq (App (Val exceptionDo)
  (Let "n" (App (Val (GoInstruction (GoAlloc go.string))) (Var "n"))
  (Let "$r0" (Let "$a0" (App (Val (GoInstruction (GoOp GoPlus go.string))) (Pair (App (Val (GoInstruction (GoLoad go.string))) (Var "n")) (Val #([W8 255] : GoString))))
  (App (Val sum64Impl) (Var "$a0")))
  (App (App (Val exceptionSeq) (Lam BAnon
  (App (Val doReturn)
  (Val #()))))
  (App (Val doExecute)
  (App (Val (GoInstruction (GoStore go.uint64))) (Pair (Var "$res0") (Var "$r0"))))))))
  (App (Val (GoInstruction (GoLoad go.uint64))) (Var "$res0")))))

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem zext_eq (b : w8) : W64 (uint.Z b) = b.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [uint.Z]

theorem rol_eq (x k : w64) (hk : uint.Z k < 64) :
    rol (uint.nat k) x = x <<< k ||| x >>> (W64 64 - k) := by
  unfold rol
  rw [BitVec.rotateLeft_def, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  have h1 : uint.nat k % 64 = uint.nat k := Nat.mod_eq_of_lt (by word)
  have h2 : (W64 64 - k).toNat = 64 - uint.nat k := by word
  rw [h1, h2]

theorem le8_eq (b0 b1 b2 b3 b4 b5 b6 b7 : w8) (r : List w8) :
    le 8 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r) =
      (((((((zero_val w64 <<< W64 8 ||| W64 (uint.Z b7)) <<< W64 8 ||| W64 (uint.Z b6)) <<< W64 8 |||
        W64 (uint.Z b5)) <<< W64 8 ||| W64 (uint.Z b4)) <<< W64 8 ||| W64 (uint.Z b3)) <<< W64 8 |||
        W64 (uint.Z b2)) <<< W64 8 ||| W64 (uint.Z b1)) <<< W64 8 ||| W64 (uint.Z b0) := by
  simp only [le, List.take, List.foldr, zext_eq, BitVec.shiftLeft_eq']
  rfl

theorem blocks_fuel (f g : Nat) (b : List w8) (v : w64 × w64 × w64 × w64)
    (hf : b.length ≤ f) (hg : b.length ≤ g) : blocks f b v = blocks g b v := by
  induction f generalizing g b v with
  | zero =>
    cases g with
    | zero => rfl
    | succ g =>
      obtain ⟨v1, v2, v3, v4⟩ := v
      simp only [blocks]
      rw [ite_eq_right (by omega)]
  | succ f ih =>
    cases g with
    | zero =>
      obtain ⟨v1, v2, v3, v4⟩ := v
      simp only [blocks]
      rw [ite_eq_right (by omega)]
    | succ g =>
      obtain ⟨v1, v2, v3, v4⟩ := v
      simp only [blocks]
      split
      · apply ih <;> (simp only [List.length_drop]; omega)
      · rfl

theorem blocks_step (b : List w8) (v1 v2 v3 v4 : w64) (hb : 32 ≤ b.length) :
    blocks b.length b (v1, v2, v3, v4) =
      blocks (b.drop 32).length (b.drop 32)
        (round v1 (le 8 b), round v2 (le 8 (b.drop 8)), round v3 (le 8 (b.drop 16)),
          round v4 (le 8 (b.drop 24))) := by
  obtain ⟨n, hn⟩ : ∃ n, b.length = n + 1 := ⟨b.length - 1, by omega⟩
  rw [hn]
  simp only [blocks]
  rw [ite_eq_left hb]
  apply blocks_fuel <;> (simp only [List.length_drop]; omega)

theorem blocks_done (b : List w8) (v : w64 × w64 × w64 × w64) (hb : b.length < 32) :
    blocks b.length b v = (v, b) := by
  obtain ⟨v1, v2, v3, v4⟩ := v
  cases h : b.length with
  | zero => rfl
  | succ n =>
    simp only [blocks]
    rw [ite_eq_right (by omega)]

theorem words_fuel (f g : Nat) (b : List w8) (h : w64)
    (hf : b.length ≤ f) (hg : b.length ≤ g) : words f b h = words g b h := by
  induction f generalizing g b h with
  | zero =>
    cases g with
    | zero => rfl
    | succ g =>
      simp only [words]
      rw [ite_eq_right (by omega)]
  | succ f ih =>
    cases g with
    | zero =>
      simp only [words]
      rw [ite_eq_right (by omega)]
    | succ g =>
      simp only [words]
      split
      · apply ih <;> (simp only [List.length_drop]; omega)
      · rfl

theorem words_step (b : List w8) (h : w64) (hb : 8 ≤ b.length) :
    words b.length b h =
      words (b.drop 8).length (b.drop 8) (rol 27 (h ^^^ round 0 (le 8 b)) * prime1 + prime4) := by
  obtain ⟨n, hn⟩ : ∃ n, b.length = n + 1 := ⟨b.length - 1, by omega⟩
  rw [hn]
  simp only [words]
  rw [ite_eq_left hb]
  apply words_fuel <;> (simp only [List.length_drop]; omega)

theorem words_done (b : List w8) (h : w64) (hb : b.length < 8) :
    words b.length b h = (h, b) := by
  cases hl : b.length with
  | zero => rfl
  | succ n =>
    simp only [words]
    rw [ite_eq_right (by omega)]

theorem take_drop_len (bs : GoString) (k : Nat) (hl : bs.length < 2 ^ 63) :
    List.take (sint.nat (W64 ↑bs.length) - k) (List.drop k bs) = bs.drop k := by
  have : sint.nat (W64 ↑bs.length) = bs.length := by word
  rw [this]
  apply List.take_of_length_le
  simp

/-- The value of `sum64`'s first `let`: the lanes merged after the block loop (or `prime5`), and
what is left of the input. -/
def headOf (b : List w8) : w64 × List w8 :=
  if 32 ≤ b.length then
    let vb := blocks b.length b (prime1 + prime2, prime2, 0, -prime1)
    let v := vb.1
    let h := rol 1 v.1 + rol 7 v.2.1 + rol 12 v.2.2.1 + rol 18 v.2.2.2
    (mergeRound (mergeRound (mergeRound (mergeRound h v.1) v.2.1) v.2.2.1) v.2.2.2, vb.2)
  else (prime5, b)

theorem sum64_eq (b : List w8) :
    sum64 b = avalanche (rest (words (headOf b).2.length (headOf b).2
      ((headOf b).1 + BitVec.ofNat 64 b.length)).2 (words (headOf b).2.length (headOf b).2
      ((headOf b).1 + BitVec.ofNat 64 b.length)).1) := rfl

/-- The value of `rest`'s first `let`. -/
def restHead (b : List w8) (h : w64) : w64 × List w8 :=
  if 4 ≤ b.length then (rol 23 (h ^^^ le 4 b * prime1) * prime2 + prime3, b.drop 4) else (h, b)

/-- One step of `rest`'s loop over single bytes. -/
def byteStep (h : w64) (byte : w8) : w64 := rol 11 (h ^^^ byte.zeroExtend 64 * prime5) * prime1

theorem rest_eq (b : List w8) (h : w64) :
    rest b h = (restHead b h).2.foldl byteStep (restHead b h).1 := rfl

theorem wp_rolImpl (x k : w64) (hk : uint.Z k < 64) :
    {{ (True : IProp GF) }}
      (App (App (Val rolImpl) (Val #x)) (Val #k))
    {{ RET #(rol (uint.nat k) x); True }} := by
  wp_start
  wp_auto
  rw [rol_eq x k hk]
  wp_end

theorem wp_u64Impl (b : GoString) (hb : 8 ≤ b.length) :
    {{ (True : IProp GF) }}
      (App (Val u64Impl) (Val #b))
    {{ (r : w64), RET #r; ⌜r = le 8 b⌝ }} := by
  match b, hb with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r, _ =>
  wp_start
  wp_auto
  iapply HΦ
  ipureintro
  rw [le8_eq]

theorem wp_u32Impl (b : GoString) (hb : 4 ≤ b.length) :
    {{ (True : IProp GF) }}
      (App (Val u32Impl) (Val #b))
    {{ (r : w64), RET #r; ⌜r = le 4 b⌝ }} := by
  match b, hb with
  | b0 :: b1 :: b2 :: b3 :: r, _ =>
  wp_start
  wp_auto
  iapply HΦ
  ipureintro
  simp only [le, List.take, List.foldr, zext_eq, BitVec.shiftLeft_eq']
  rfl

theorem wp_roundImpl (acc input : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val roundImpl) (Val #acc)) (Val #input))
    {{ (r : w64), RET #r; ⌜r = round acc input⌝ }} := by
  wp_start
  wp_auto
  wp_apply (wp_rolImpl _ (W64 31) (by decide))
  iapply HΦ
  ipureintro
  rfl

theorem wp_mergeRoundImpl (acc v : w64) :
    {{ (True : IProp GF) }}
      (App (App (Val mergeRoundImpl) (Val #acc)) (Val #v))
    {{ (r : w64), RET #r; ⌜r = mergeRound acc v⌝ }} := by
  wp_start
  wp_auto
  wp_apply wp_roundImpl as %r %Hr
  subst Hr
  iapply HΦ
  ipureintro
  rfl

theorem wp_avalancheImpl (h : w64) :
    {{ (True : IProp GF) }}
      (App (Val avalancheImpl) (Val #h))
    {{ (r : w64), RET #r; ⌜r = avalanche h⌝ }} := by
  wp_start
  wp_auto
  iapply HΦ
  ipureintro
  simp only [avalanche, BitVec.ushiftRight_eq']
  rfl

theorem wp_sum64Impl' (s : GoString) :
    {{ (True : IProp GF) }}
      (App (Val sum64Impl) (Val #s))
    {{ (r : w64), RET #r; ⌜r = sum64 s⌝ }} := by
  wp_start
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen
  wp_join iprop(∃ (hw : w64) (bw : GoString),
      "h" ∷ h_ptr ↦ hw ∗ "b" ∷ b_ptr ↦ bw ∗ "%Hhb" ∷ ⌜(hw, bw) = headOf s⌝)
    with [h b] as ⟨%hw, %bw, h, b, %Hhb⟩
  · have h32 : 32 ≤ s.length := by word
    ihave HI : (∃ (bs : GoString) (w1 w2 w3 w4 : w64),
       "b" ∷ b_ptr ↦ bs ∗ "v1" ∷ v1_ptr ↦ w1 ∗ "v2" ∷ v2_ptr ↦ w2 ∗ "v3" ∷ v3_ptr ↦ w3 ∗
       "v4" ∷ v4_ptr ↦ w4 ∗
       "%Hinv" ∷ ⌜blocks bs.length bs (w1, w2, w3, w4) =
         blocks s.length s (prime1 + prime2, prime2, 0, -prime1)⌝ : IProp GF) $$ [b v1 v2 v3 v4]
    · iexists s, _, _, _, _
      iframe
      ipureintro
      rfl
    wp_for HI
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen'
    wp_if_destruct
    · have hb : 32 ≤ bs.length := by
        have h := go.intoVal_inj Hif; simp only [decide_eq_true_eq] at h; word
      wp_apply wp_u64Impl bs (by omega) as %r1 %Hr1
      wp_apply wp_roundImpl as %x1 %Hx1
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      split
      rotate_left
      · rename_i hc; exfalso; apply hc; word
      rw [take_drop_len _ _ Hlen']
      wp_apply wp_u64Impl (bs.drop 8) (by simp; omega) as %r2 %Hr2
      wp_apply wp_roundImpl as %x2 %Hx2
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      split
      rotate_left
      · rename_i hc; exfalso; apply hc; word
      rw [take_drop_len _ _ Hlen']
      wp_apply wp_u64Impl (bs.drop 16) (by simp; omega) as %r3 %Hr3
      wp_apply wp_roundImpl as %x3 %Hx3
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      split
      rotate_left
      · rename_i hc; exfalso; apply hc; word
      rw [take_drop_len _ _ Hlen']
      wp_apply wp_u64Impl (bs.drop 24) (by simp; omega) as %r4 %Hr4
      wp_apply wp_roundImpl as %x4 %Hx4
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      split
      rotate_left
      · rename_i hc; exfalso; apply hc; word
      rw [take_drop_len _ _ Hlen']
      wp_auto
      wp_for_post
      iframe
      iexists bs.drop 32, x1, x2, x3, x4
      iframe
      ipureintro
      rw [← Hinv, blocks_step _ _ _ _ _ hb, Hx1, Hx2, Hx3, Hx4, Hr1, Hr2, Hr3, Hr4]
    · have hP : ¬ (sint.Z (W64 32) ≤ sint.Z (W64 ↑bs.length)) := fun h => Hif (by rw [decide_eq_true h])
      simp only [decide_eq_false hP, Bool.false_eq_true, ↓reduceIte]
      wp_auto
      have hb : bs.length < 32 := by word
      wp_apply (wp_rolImpl _ (W64 1) (by decide))
      wp_apply (wp_rolImpl _ (W64 7) (by decide))
      wp_apply (wp_rolImpl _ (W64 12) (by decide))
      wp_apply (wp_rolImpl _ (W64 18) (by decide))
      wp_apply wp_mergeRoundImpl as %m1 %Hm1
      wp_apply wp_mergeRoundImpl as %m2 %Hm2
      wp_apply wp_mergeRoundImpl as %m3 %Hm3
      wp_apply wp_mergeRoundImpl as %m4 %Hm4
      wp_join_done
      iexists _, _
      iframe
      ipureintro
      rw [headOf, ite_eq_left h32, ← Hinv, blocks_done _ _ hb, Hm4, Hm3, Hm2, Hm1]
  · iexists _, _
    iframe
    ipureintro
    rw [headOf, ite_eq_right (by word)]
    rfl
  -- after the `if`: `h += uint64(n)`, then the 8-byte words
  ihave HW : (∃ (bs : GoString) (hv : w64),
      "b" ∷ b_ptr ↦ bs ∗ "h" ∷ h_ptr ↦ hv ∗
      "%Hinv" ∷ ⌜words bs.length bs hv = words bw.length bw (hw + BitVec.ofNat 64 s.length)⌝ :
      IProp GF) $$ [b h]
  · iexists bw, _
    iframe
    ipureintro
    rw [show (W64 ↑s.length : w64) = BitVec.ofNat 64 s.length by word]
  wp_for HW
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen'
  wp_if_destruct
  · have hb : 8 ≤ bs.length := by
      have h := go.intoVal_inj Hif; simp only [decide_eq_true_eq] at h; word
    wp_apply wp_u64Impl bs hb as %r1 %Hr1
    wp_apply wp_roundImpl as %x1 %Hx1
    wp_apply (wp_rolImpl _ (W64 27) (by decide))
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    split
    rotate_left
    · rename_i hc; exfalso; apply hc; word
    rw [take_drop_len _ _ Hlen']
    wp_auto
    wp_for_post
    iframe
    iexists bs.drop 8, _
    iframe
    ipureintro
    rw [← Hinv, words_step _ _ hb, Hx1, Hr1]
    rfl
  have hP : ¬ (sint.Z (W64 8) ≤ sint.Z (W64 ↑bs.length)) := fun h => Hif (by rw [decide_eq_true h])
  simp only [decide_eq_false hP, Bool.false_eq_true, ↓reduceIte]
  have hb : bs.length < 8 := by word
  have Hwb : (hv, bs) = words bw.length bw (hw + BitVec.ofNat 64 s.length) := by
    rw [← Hinv, words_done _ _ hb]
  clear Hinv
  wp_auto
  -- the 4-byte word
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen3
  wp_join iprop(∃ (hr : w64) (br : GoString),
      "h" ∷ h_ptr ↦ hr ∗ "b" ∷ b_ptr ↦ br ∗ "%Hrh" ∷ ⌜(hr, br) = restHead bs hv⌝)
    with [h b] as ⟨%hr, %br, h, b, %Hrh⟩
  · have h4 : 4 ≤ bs.length := by word
    wp_apply wp_u32Impl bs h4 as %r1 %Hr1
    wp_apply (wp_rolImpl _ (W64 23) (by decide))
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    split
    rotate_left
    · rename_i hc; exfalso; apply hc; word
    rw [take_drop_len _ _ Hlen3]
    wp_auto
    wp_join_done
    iexists _, _
    iframe
    ipureintro
    rw [restHead, ite_eq_left h4, Hr1]
    rfl
  · iexists _, _
    iframe
    ipureintro
    rw [restHead, ite_eq_right (by word)]
  -- the single bytes
  ihave HB : (∃ (bs' : GoString) (hv' : w64),
      "b" ∷ b_ptr ↦ bs' ∗ "h" ∷ h_ptr ↦ hv' ∗
      "%Hinv" ∷ ⌜bs'.foldl byteStep hv' = rest bs hv⌝ : IProp GF) $$ [b h]
  · iexists br, hr
    iframe
    ipureintro
    rw [rest_eq, ← Hrh]
  wp_for HB
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hlen4
  wp_if_destruct
  · cases bs' with
    | nil =>
      exfalso
      have h := go.intoVal_inj Hif; simp only [decide_eq_true_eq] at h; simp at h
    | cons c t =>
      simp only [List.getElem?_cons_zero]
      wp_auto
      wp_apply (wp_rolImpl _ (W64 11) (by decide))
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      split
      rotate_left
      · rename_i hc; exfalso; apply hc; simp only [List.length_cons] at Hlen4 ⊢; word
      rw [take_drop_len _ _ Hlen4]
      wp_auto
      wp_for_post
      iframe
      iexists t, _
      iframe
      ipureintro
      rw [← Hinv, List.foldl_cons, byteStep, zext_eq]
      rfl
  · have hP : ¬ (sint.Z (W64 0) < sint.Z (W64 ↑bs'.length)) :=
      fun h => Hif (by rw [decide_eq_true h])
    simp only [decide_eq_false hP, Bool.false_eq_true, ↓reduceIte]
    have hb : bs' = [] := by
      apply List.eq_nil_of_length_eq_zero; word
    subst hb
    wp_auto
    wp_apply wp_avalancheImpl as %a %Ha
    iapply HΦ
    ipureintro
    rw [Ha, sum64_eq, ← Hhb]
    simp only
    rw [← Hwb]
    simp only
    rw [← Hinv]
    rfl

/-- **`sum64Impl` computes `xxhash.sum64`.** -/
theorem wp_sum64Impl (s : GoString) :
    {{ (True : IProp GF) }}
      (App (Val sum64Impl) (Val #s))
    {{ RET #(sum64 s); True }} := by
  wp_start_folded
  wp_apply wp_sum64Impl' as %r %Hr
  subst Hr
  wp_end

/-- **`descIdImpl n` computes `xxhash.sum64 (n ++ [0xff])`** (`prometheus.descId n`). -/
theorem wp_descIdImpl (n : GoString) :
    {{ (True : IProp GF) }}
      (App (Val descIdImpl) (Val #n))
    {{ RET #(sum64 (n ++ [255#8])); True }} := by
  wp_start
  wp_auto
  wp_apply wp_sum64Impl
  rw [show W8 255 = 255#8 from rfl]
  wp_end

end proof

end xxhash
end EtcdGrove
end Perennial
