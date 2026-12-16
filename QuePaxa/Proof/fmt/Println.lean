/-
**Trust-boundary axiom** (dsv-fix4, mit-pdos/etcd-grove#49 fix 4): `fmt.Println(a...)` of operands `printOk` allows (`nil` or a well-formed basic value,
`fmt.ArgWf`; or an error whose `Error()` returns, `models_lab.errAny`, that is not a
`fmt.Formatter`) returns, giving the slice back (the spec `raxos.hyp.fmt.Println.spec`,
`QuePaxa/Proof/raxos/Hyp.lean`). Perennial leaves `fmt.Println` untranslated
(`Perennial/Code/fmt.toml`). Go's `print.go`: `Println` is `Fprintln(os.Stdout, a...)`, which
formats each operand with `%v` (`printArg`: a basic value by its kind, no method; an error's
`Error()` after checking `Formatter`) and writes the result once to `os.Stdout`, returning the write
error, never panicking on it. The premise `raxos.hyp.PrintlnHyp` of QuePaxa's statement until
dsv-fix4, its field verbatim. **Condition** (the review's): `os.Stdout` holds the runtime's valid
`*os.File` (Go panics after `os.Stdout = &os.File{}`); Perennial's model leaves `os.Stdout`
unallocated, so no proof here can write it: when Perennial models it as a writable variable, this
axiom needs that premise. Review: `notes/axiom-review/dsv-fix4/quepaxa-misc.md`.

(etcd-grove#94 pinP, 2026-12-16) The axiom is `raxos.hyp.fmt.Println.implOk`, of Perennial's `opaque` body
`fmt.Println.impl` (QuePaxa calls Perennial's `fmt.Println`), with the witness
`raxos.hyp.fmt.Println.implOk_witness`; `raxos.hyp.fmt.Println.wp_proof` is a theorem from it.
-/
module

public import QuePaxa.Proof.raxos.Hyp

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section ax
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- `raxos.hyp.fmt.Println.spec` (`QuePaxa/Proof/raxos/Hyp.lean`) of a body `impl` in place of the table
entry. -/
abbrev raxos.hyp.fmt.Println.implSpec (impl : val) : Prop :=
  ∀ (arg : GoSlice) (xs : List GoInterface) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ □ ([∗list] x ∈ xs, raxos.hyp.fmt.printOk x) ∗
        arg ↦*{dq} xs }}
      (App (Val impl) (Val #arg))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); arg ↦*{dq} xs }}

include sem in
/-- **Trust-boundary axiom** (the file header).

(etcd-grove#94 pinP, 2026-12-16) Stated of Perennial's `opaque` body `fmt.Println.impl`
(`TrustedCode/fmt.lean`, goose `trusted`), to which `fmt`'s `Assumptions` pin the table entry
(`Println_unfold`); until then the axiom `raxos.hyp.fmt.Println.wp_proof` over the entry itself, which an
instance could bind to another body. -/
axiom raxos.hyp.fmt.Println.implOk [_root_.Perennial.fmt.Assumptions] :
  raxos.hyp.fmt.Println.implSpec (GF := GF) (hG := hG) _root_.Perennial.fmt.Println.impl

/-- **A model of `fmt.Println.impl`**: the body that returns `(0, nil)` (nothing written, no error)
has `raxos.hyp.fmt.Println.implSpec`, in every semantics instance, so interpreting the `opaque` as it
turns `raxos.hyp.fmt.Println.implOk` into this theorem. -/
theorem raxos.hyp.fmt.Println.implOk_witness :
    raxos.hyp.fmt.Println.implSpec (GF := GF) (hG := hG)
      (λ: "a", Val (PairV #(W64 0) #GoInterface.nil) : val) := by
  intro arg xs dq
  wp_start as ⟨#Hok, Harg⟩
  try wp_auto
  iapply HΦ
  iexact Harg

end ax

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : _root_.Perennial.fmt.Assumptions]

/-- `raxos.hyp.fmt.Println.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem raxos.hyp.fmt.Println.wp_proof : raxos.hyp.fmt.Println.spec (GF := GF) (hG := hG) := by
  unfold raxos.hyp.fmt.Println.spec
  simp only [func_unfold]
  exact raxos.hyp.fmt.Println.implOk

end link

end Perennial
