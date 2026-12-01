/-
The definitions, specs and lemmas of `MkClientProof.lean` that its proofs do not need (split out for the import tiers, CLAUDE.md "Import tiers": its importers that are not linking modules import this module, and see no proof).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.OpProofDefs
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.KitLib
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.DeployFns
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.time

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open VsrModel VsrGhost

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote

attribute [local instance] GooseGlobalGS.gooseInvGS
attribute [local instance] Perennial.github_com.tangledbytes.go_vsr.examples.vsrnet.jsonCodec

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable [encoding.json.DecoderRep GF]

local notation "kpkg" => pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet

set_option goose.wp.extras true

/-- `mkClient(d, conf, c)`: client `c`'s system, its counter at 1. -/
abbrev mkClient.spec : Prop :=
  ∀ (γ : Names) (c : Nat) (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment) (cf : Conf),
  c < VsrWire.Cfg.cfgD.nc →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ vr_dist.deployRepr v VsrWire.Cfg.cfgD ∗
      confOk (G := hG.goose_globalGS) γ cf ∗ pkg.network.netProtos γ ∗
      sysInv (G := hG.goose_globalGS) γ ∗ regInv (G := hG.goose_globalGS) γ ∗
      nextReq (G := hG.goose_globalGS) γ (c + 1) 1 ∗
      encoding.json.kitCodecOk vsrnet.scanF ∗ encoding.json.codecFresh (GF := GF) }}
    (App (App (App (Val (@! github_com.tangledbytes.go_vsr.examples.vsrnet.mkClient)) (Val #v))
      (Val #cf)) (Val #(W64 (c : Int))))
  {{ (x : Loc), RET #x; sysRes γ c (interface.mkOk (go.GoType.PointerType Sys.ty) #x) 1 }}

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
