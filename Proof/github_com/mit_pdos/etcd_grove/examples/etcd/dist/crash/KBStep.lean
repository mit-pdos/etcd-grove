/-
**R4 point 4: the backend payload's step law** (B4-R, 2026-12-05, `notes/etcd-crash-b4r-r4.md`, "Point 4"). The
crash-mode backend's commit invariant moves its payload `KB Dl Dn` at each commit by `kbStepI KB IC`
(`InvBackend.lean`), for every `Dl Dn`. For `srvKBW` (`CrashImageK.lean`) that law is not provable at any `IC` of
the committed data alone: the step must keep the counters' bounds `c ≤ metaIdxOf _ + 1`, `f ≤ metaIdxOf _`, which
`KB Dl Dn` relates to `Dl`/`Dn`, not to the new data `S`. (v2's `IC0 := ⌜S = D⌝` gives the identity only at
`Dn = D`.) The payload pinned at a floor `D0` does have one: `srvKBWF D0` bounds the counters by `D0`'s index and
asks of every data it names an index at least `D0`'s; its `IC` is `srvICF D0` (an image whose index is at least
`D0`'s). It implies `srvKBW` (`srvKBWF_srvKBW`). The old backend, the new one and `.kept`'s are its instances at
their opening data (`srvKBWF_open`). The certificate law (`kbIcLaw` at `srvICF`) is the open part (R1-c1).
Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.CrashImageK

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK

open Iris Iris.BI Iris.ProofMode Fs backend bkImage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section kb
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The payload at the floor `D0`**: `srvKBW`'s, with the counters bounded by `D0`'s meta index and every data it
names at an index at least `D0`'s. -/
def srvKBWF (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (D0 Dl Dn : Data) : IProp GF :=
  iprop(bkPayload γ ρo Dl Dn ∗
    ⌜uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf Dl) ∧ uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf Dn)⌝ ∗
    (∃ c : Nat, monoNatAuthOwn γm 1 c ∗ ⌜c ≤ uint.nat (metaIdxOf D0) + 1⌝) ∗
    (∃ f : Nat, monoNatAuthOwn γf 1 f ∗ ⌜f ≤ uint.nat (metaIdxOf D0)⌝))

/-- **The certificate at the floor `D0`**: the committed data is an image, at an index at least `D0`'s. -/
def srvICF (γ : SrvRaft) (ρo : ReqNames) (D0 S : Data) : IProp GF :=
  iprop(□ bkImgAny γ ρo S ∗ ⌜uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf S)⌝)

/-- The floored payload is `srvKBW`'s (what the crash lemma reads). -/
theorem srvKBWF_srvKBW (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (D0 Dl Dn : Data) :
    srvKBWF (GF := GF) γ ρo γm γf D0 Dl Dn ⊢ srvKBW γ ρo γm γf Dl Dn := by
  unfold srvKBWF srvKBW
  iintro ⟨Hp, %hD, ⟨%c, Hc, %hc⟩, ⟨%f, Hf, %hf⟩⟩
  iframe Hp
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; omega
  · iexists f; iframe Hf; ipureintro; omega

/-- At the opening data the floored payload is `srvKBW`'s at `(D0, D0)`. -/
theorem srvKBWF_open (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (D0 : Data) :
    srvKBW (GF := GF) γ ρo γm γf D0 D0 ⊢ srvKBWF γ ρo γm γf D0 D0 D0 := by
  unfold srvKBWF srvKBW
  iintro ⟨Hp, ⟨%c, Hc, %hc⟩, ⟨%f, Hf, %hf⟩⟩
  iframe Hp
  isplitr
  · ipureintro; omega
  isplitl [Hc]
  · iexists c; iframe Hc; ipureintro; omega
  · iexists f; iframe Hf; ipureintro; omega

/-- **The step law of the floored payload** (`kbStepI` at `srvICF`): the new pair names `S` and one of the old two,
all images at an index at least `D0`'s; the counters are untouched. -/
theorem srvKBWF_step (γ : SrvRaft) (ρo : ReqNames) (γm γf : GName) (D0 : Data) :
    ⊢ kbStepI (GF := GF) (srvKBWF γ ρo γm γf D0) (srvICF γ ρo D0) := by
  unfold kbStepI
  imodintro
  iintro %Dl %Dn %S HK #HI
  unfold srvKBWF srvICF bkPayload
  icases HK with ⟨⟨#Hl, #Hn⟩, %hD, Hc, Hf⟩
  icases HI with ⟨#HS, %hS⟩
  imodintro
  iframe Hc Hf
  by_cases hSn : S = Dn
  · simp only [hSn, ↓reduceIte]
    iframe Hl Hn
    ipureintro; exact hD
  · simp only [hSn, ↓reduceIte]
    iframe Hn HS
    ipureintro; exact ⟨hD.2, hS⟩

end kb

end crashK
end EtcdGrove
end Perennial
