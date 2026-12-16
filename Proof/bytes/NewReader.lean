/-
The proof of `bytes.NewReader` over its translated body (Perennial `Code/bytes.lean`, go1.26.11
`bytes/reader.go:159`: `return &Reader{b, 0, -1}`). Until #94 pinP (2026-12-16) an axiom, with
`NewReader` names-only in Perennial (`notes/axiom-review/bytes-newreader.md`).
-/
module

public import Spec.bytes.NewReader

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

theorem bytes.NewReader.wp_proof : bytes.NewReader.spec (GF := GF) (hG := hG) := by
  intro b bs dq
  wp_start as Hb
  ihave %Hlen := ownSlice_len $$ Hb
  wp_auto
  iapply HΦ
  unfold bytes.readerAt
  iexists _, bs, dq
  iframe
  ipureintro
  refine ⟨by word, by word, ?_⟩
  simp only
  rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero]

end proof

end EtcdGrove
end Perennial
