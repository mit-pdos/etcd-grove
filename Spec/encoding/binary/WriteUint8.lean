/-
`binary.Write(w, binary.BigEndian, v)` of a `uint8`, stated over `w`'s `Write`. Proved in `Proof/encoding/binary/WriteUint8.lean`.
Lean-first.
-/
module

public import Proof.encoding.binary.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `binary.Write(w, binary.BigEndian, v)` of a `uint8` (the msgappv2 encoder's frame tag) makes one `w.Write` of a fresh slice of
the byte and returns that call's error. This is `Write`'s fast path: `intDataSize`'s type switch matches `uint8` itself only, so a
named type of underlying type `uint8` takes the reflection path, which this spec does not cover (it did, as an axiom, until
2026-12-23; no caller passes one). -/
abbrev binary.WriteUint8.spec : Prop :=
  ∀ (wi : GoInterfaceOk) (v : w8) (P : IProp GF)
    (Q : w64 → GoInterface → IProp GF),
    ⊢ (□ ∀ sl : GoSlice, {{ sl ↦* [v] ∗ P }}
        (App (Val #(methods wi.ty go!"Write" wi.v)) (Val #sl))
        {{ (n : w64) (err : GoInterface), RET (PairV #n #err); Q n err }}) -∗
      {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.binary ∗ P }}
        (App (App (App (Val (@! _root_.Perennial.encoding.binary.Write))
          (Val #(GoInterface.ok wi))) (Val #bigEndianOrder))
          (Val #(interface.mkOk go.uint8 #v)))
      {{ (err : GoInterface), RET #err; ∃ n, Q n err }}

end spec

end EtcdGrove
end Perennial
