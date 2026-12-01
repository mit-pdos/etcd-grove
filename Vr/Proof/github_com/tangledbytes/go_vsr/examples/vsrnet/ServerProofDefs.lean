/-
The definitions, specs and lemmas of `ServerProof.lean` that its proofs do not need (split out for the import tiers, CLAUDE.md "Import tiers": its importers that are not linking modules import this module, and see no proof).
-/
module

public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.KitLib
public import Vr.Proof.github_com.tangledbytes.go_vsr.examples.vsrnet.DeployFns
public import Vr.Spec.github_com.tangledbytes.go_vsr.examples.vsrnet.WellFormed
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.replica
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.ipv4port
public import Vr.Proof.github_com.tangledbytes.go_vsr.Proof.ipv4port.Rank
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.network
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.events
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.vsrkv
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.time
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.json
public import Perennial.Spec.time.Sleep

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open VsrModel VsrGhost

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

attribute [local instance] Perennial.github_com.tangledbytes.go_vsr.examples.vsrnet.jsonCodec

/-! ## The server machine's share -/

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [G : GooseGlobalGS .hasLC GF] [π : NetProtoGS]

/-- Server `i`'s share of the start (the lab's `serverRes`; see the file header): with its replica's
initial model state, at its replica ID `VsrWire.rid i`. -/
def srvShare (γ : Names) (i : Nat) : IProp GF :=
  iprop(VsrWire.protos γ ∗ confProtos γ ∗ sysInv γ ∗ regInv γ ∗
    repOwn γ (VsrWire.rid i) VsrModel.initRep)

instance srv_protos_persistent (γ : Names) : Persistent (VsrWire.protos (G := G) γ) := by
  unfold VsrWire.protos; infer_instance

end defs

section defs2
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
variable [π : NetProtoGS] [encoding.json.DecoderRep GF]

end defs2

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable [vsrCfg : VsrWire.Cfg]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.tangledbytes.go_vsr.examples.vsrnet.Assumptions]
variable [π : NetProtoGS]
variable [encoding.json.DecoderRep GF] [encoding.json.EncoderRep GF]
variable [vw_sem : github_com.tangledbytes.go_vsr.examples.vsrwire.Assumptions]

local notation "kpkg" => pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet

set_option goose.wp.extras true

/-- `replicaID(d, i)`: server `i`'s replica ID, `VsrWire.rid i` (its go-vsr address's rank among the
members: its position among them sorted by `sort.Sort(ipv4port.ByLess)`, `ipv4port.rank_sorted`). -/
abbrev replicaID.spec : Prop :=
  ∀ (i : Nat), i < VsrWire.Cfg.cfgD.ns →
  ∀ (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment),
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ vr_dist.deployRepr v VsrWire.Cfg.cfgD }}
    (App (App (Val (@! github_com.tangledbytes.go_vsr.examples.vsrnet.replicaID)) (Val #v))
      (Val #(W64 (i : Int))))
  {{ RET #(W64 (VsrWire.rid i : Int)); True }}

/-- `runReplica(d, conf, i)`: server `i`'s replica (ID `VsrWire.rid i`) of the configuration (every
server a replica) at server `i`'s go-vsr address, every server's go-vsr address a member; the event
loop forever. -/
abbrev runReplica.spec : Prop :=
  ∀ (γ : Names) (i : Nat) (n h r : Nat), ConfOk VsrWire.Cfg.cfgD.ns n h r → i < VsrWire.Cfg.cfgD.ns →
  ∀ (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment),
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ vr_dist.deployRepr v VsrWire.Cfg.cfgD ∗
      VsrWire.protos (G := hG.goose_globalGS) γ ∗ sysInv (G := hG.goose_globalGS) γ ∗
      regInv (G := hG.goose_globalGS) γ ∗
      repOwn (G := hG.goose_globalGS) γ (VsrWire.rid i) VsrModel.initRep ∗
      fact (G := hG.goose_globalGS) γ (.size n) ∗ encoding.json.codecFresh (GF := GF) }}
    (App (App (App (Val (@! github_com.tangledbytes.go_vsr.examples.vsrnet.runReplica)) (Val #v))
      (Val #(confOf n h r))) (Val #(W64 (i : Int))))
  {{ RET #(); False }}

/-- **`Server(d, i)`**: server `i`'s machine, on the well-formed deployment `d` holds
(`VsrWire.Cfg.cfgD`), given the start's share (`srvShare`) and encoding/json's fresh registry
(`codecFresh`, from the machine's boot); it never returns. -/
abbrev Server.spec : Prop :=
  ∀ (γ : Names) (i : Nat) (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment),
  i < VsrWire.Cfg.cfgD.ns →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ vr_dist.deployRepr v VsrWire.Cfg.cfgD ∗
      srvShare (G := hG.goose_globalGS) γ i ∗ encoding.json.codecFresh (GF := GF) }}
    (App (App (Val (@! github_com.tangledbytes.go_vsr.examples.vsrnet.Server)) (Val #v))
      (Val #(W64 (i : Int))))
  {{ RET #(); False }}

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet
end Perennial
