/-
`io.ReadAll(r)` of a reader keeping Go's own reader contract (`io.readerOkOut io.scratchOut`: the
bytes of `p` past `n` are arbitrary, "it may use all of p as scratch space during the call",
`io/io.go`), where Perennial's `io.ReadAll.spec` takes `io.readerOk` (those bytes unchanged), which
`http.MaxBytesReader`'s reader does not keep (`notes/axiom-review/http-maxbytes.md`). The same
post. Lean-first (#85, 2026-12-04), for the peer lease handler. **Interim**: it goes once
Perennial's `io.ReadAll.spec` takes `io.readerOkOut io.scratchOut` (`notes/perennial-changes.md`).
-/
module

public import Perennial.Spec.io.ReadAll

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : io.Assumptions]

/-- `io.ReadAll(r)` of a reader keeping `io.readerOkOut io.scratchOut` with the state `S` and the
errors `E`, from `S r0`: as `io.ReadAll.spec`. -/
abbrev io.ReadAllScratch.spec : Prop :=
  ∀ (ri : GoInterfaceOk) (S : List w8 → IProp GF) (E : List w8 → GoInterface → IProp GF)
    (r0 : List w8) (eof : GoInterface),
  (∀ r, S r ⊢ ⌜r.length < 2 ^ 60⌝) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗ io.readerOkOut io.scratchOut ri S E ∗
      globalAddr io.EOF ↦□ eof ∗ S r0 }}
    (App (Val (@! io.ReadAll)) (Val #(interface.ok ri)))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err);
      ∃ ys : List w8, sl ↦* ys ∗ S (r0 ++ ys) ∗
        (⌜err = interface.nil⌝ ∗ □ E (r0 ++ ys) eof ∨
          ⌜err ≠ interface.nil ∧ err ≠ eof⌝ ∗ □ E (r0 ++ ys) err) }}

end spec

end EtcdGrove
end Perennial
