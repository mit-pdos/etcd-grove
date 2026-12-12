/- Lean-first (no Rocq counterpart).

**The deployment's start** (phase 2 interface hub, `notes/chord-plain-plan.md` §7): on a well-formed
deployment, from every node address unset and the protocol library's registry (`regCtx`), set each
address's protocols to go-chord's wire over the deployment's vnodes (`reqProto`, `repProto`), which
gives `chordNet (isDeplVnode d)`: every deployment vnode's host speaks the wire. It is persistent,
so it is every machine's share, in every generation (a restarted machine finds it as it was).
-/
module

public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.DeployDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace chord_dist

open github_com.armon.go_chord

section start
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [Gg : GooseGlobalGS hlc GF]
variable [π : NetProtoGS]

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The start** (see the file header). -/
theorem chord_start (d : Deployment) (hd : d.WF) :
    ⊢ regCtx (Gg := Gg) -∗ ([∗list] a ∈ d.nodes, addrUnset (Gg := Gg) a) ={⊤}=∗
      chordNet (Gg := Gg) (isDeplVnode d) := by
  iintro #Hreg Hs
  imod addrs_set_proto (Gg := Gg) ⊤ (fun _ => reqProto (GF := GF) (isDeplVnode d))
    (fun _ => repProto (Gg := Gg) (isDeplVnode d)) d.nodes $$ Hreg Hs with #Hps
  imodintro
  unfold chordNet
  imodintro
  iintro %v %hv
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hv.1
  unfold chordAddr
  iapply (BigSepL.bigSepL_lookup (Φ := fun _ a => addrProto (Gg := Gg) a
    (reqProto (GF := GF) (isDeplVnode d)) (repProto (Gg := Gg) (isDeplVnode d))) hk) $$ Hps

end start

end chord_dist

end Perennial
