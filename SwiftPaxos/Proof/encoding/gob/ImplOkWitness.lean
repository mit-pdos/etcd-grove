/-
**Witness of `encoding/gob`'s `implOk` axioms** (etcd-grove#94 N10, 2026-12-15): `X.implSpec` of a concrete
model body, for every library vocabulary (any `SwiftNetPkgState`, `swiftLibsOf π` included), proved in
every semantics instance with Lean's three axioms only (coordinator-E 7742304004, 7742502006).
- `Decoder.Decode`: the model returns a non-nil error having read nothing (`data = []`), the post's
  error branch, which the real `Decode` also takes (e.g. on a read error, `decoder.go:195`).
`NewEncoder`, `NewDecoder` and `Encoder.EncodeW` have none: their posts are the opaque vocabulary of
`Vocab.lean` (`encoderTok`, `decoderTok`, `wireBytes`), which no closed model can produce
(`notes/axiom-review/pinN10-unreached.md`: a shared model of gob's vocabulary is needed).
-/
module

public import SwiftPaxos.Proof.encoding.gob.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.encoding.gob

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net Dsv

attribute [local instance] netShaExts netShaExtsSemantics netShaExtsInterp
  GooseGlobalGS.gooseInvGS netShaExts_has netShaExts_hasSha256 netShaExts_hasClock

section witnesses
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [github_com.imdea_software.swiftpaxos.SwiftNetPkgState GF]

/-- `Decode`'s model: it fails, having read nothing. -/
theorem Decoder.Decode.implOk_witness :
    Decoder.Decode.implSpec (GF := GF)
      (λ: "dec", λ: "e", #(interface.mkOk go.bool #true) : val) := by
  intro dec rd I R l
  wp_start as ⟨_, HI, _, _⟩
  iapply HΦ
  iexists []
  rw [List.append_nil]
  iframe HI
  iright
  ipureintro
  intro h
  cases h

end witnesses

end Perennial.encoding.gob
