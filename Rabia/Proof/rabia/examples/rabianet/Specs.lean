/-
The specs and lemmas the driver's machine proofs share (CLAUDE.md, "Import tiers": a proof file sees
its callees through their specs only; was `KitSpecs.lean`): the deployment's address slices'
(`netAddrs(d)`, `serveAddrs(d)`), `choose(ns)`'s and `attempt()`'s specs, the network callees of the
configuration protocol (`ConfNetDeps`), and the lemmas `ClientProof` and `ServerProof` share with
`ConfProof`. The three entry points' specs are in `Rabia/Spec/rabia/examples/rabianet/{Orch,Client,
Server}.lean`.
-/
module

public import Rabia.Proof.rabia.examples.rabianet.ClientSpec
public import Rabia.Proof.rabia.examples.rabianet.ModelSpecs
public import Net.Proof.net.ConnRead
public import Rabia.Proof.rabia.roles.server.Spec
public import Rabia.Proof.rabia.internal.config.Spec
public import Proof.math.rand.Spec
public import Net.Spec.log.Println
public import Net.Spec.net.Dial
public import Net.Spec.net.Listen
public import Net.Spec.net.Listener__Accept
public import Net.Spec.net.Conn__Read
public import Net.Spec.net.Conn__Write
public import Net.Spec.net.Conn__Close
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Check

@[expose] public section

variable [Perennial.rabia.RbCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.rabia.examples.rabianet

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode model Net rabia.internal.message
  rabia.internal.config rabia.internal.tcp rabia

theorem range_map_get {A : Type} (f : Nat → A) (n i : Nat) (h : i < n) :
    ((List.range n).map f)[i]? = some (f i) := by
  simp [List.getElem?_range h]

/-- The servers' network addresses of a configuration the deployment can take are all of them
(`n = maxS`). -/
theorem peerStrs_eq (cf : RCfg) (h : cf.Ok) : peerStrs cf = RbCfg.cfgD.netAddrs := by
  unfold peerStrs
  rw [netAddrs_eq, h.n_eq]
  rfl

section conf
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]
variable [package_sem : rabia.examples.rabianet.Assumptions]

/-- `netAddrs(d)`: the servers' network addresses of the deployment `D` the Go value holds. -/
abbrev netAddrs.spec : Prop :=
  ∀ (v : rabia.examples.rabianet.Deployment) (D : rabia_dist.Deployment),
    {{ (rabia_dist.deployRepr v D : IProp GF) }}
      (App (Val (@! rabia.examples.rabianet.netAddrs)) (Val #v))
    {{ (sl : GoSlice), RET #sl; sl ↦* D.netAddrs }}

/-- `serveAddrs(d)`: the clients' serve addresses of the deployment `D` the Go value holds. -/
abbrev serveAddrs.spec : Prop :=
  ∀ (v : rabia.examples.rabianet.Deployment) (D : rabia_dist.Deployment),
    {{ (rabia_dist.deployRepr v D : IProp GF) }}
      (App (Val (@! rabia.examples.rabianet.serveAddrs)) (Val #v))
    {{ (sl : GoSlice), RET #sl; sl ↦* D.serveAddrs }}

/-- `choose(ns)` for the deployment's number of servers: some configuration it can take. -/
abbrev choose.spec : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet }}
      (App (Val (@! rabia.examples.rabianet.choose)) (Val #(W64 maxS)))
    {{ (cf : RCfg), RET #(confV cf); ⌜cf.Ok⌝ }}

/-- `attempt()`: some duration. -/
abbrev attempt.spec : Prop :=
    {{ isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet }}
      (App (Val (@! rabia.examples.rabianet.attempt)) (Val #()))
    {{ (d : w64), RET #d; True }}

variable [math.rand.Hyps GF]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions] [go.BasicIntoValInj]

/-- The network callees of the configuration protocol (`sendConf`, `awaitConf`) and
`Config.CalcConstants` (`configure`): hypotheses of `ConfProof`'s proofs. -/
structure ConfNetDeps : Prop where
  dial : net.Dial.spec (GF := GF) (hG := hG)
  listen : net.Listen.spec (GF := GF) (hG := hG)
  accept : net.Listener.Accept.spec (GF := GF) (hG := hG)
  read : net.Conn.Read.spec (GF := GF) (hG := hG)
  write : net.Conn.Write.spec (GF := GF) (hG := hG)
  close : net.Conn.Close.spec (GF := GF) (hG := hG)
  readFullLt : net.io.ReadFull.specLt (GF := GF) (hG := hG)
  calcConstants : Config.CalcConstants.spec (GF := GF)
  println : log.Println.spec (GF := GF) (hG := hG)

theorem cfgIs_ok' (γ : RabiaNames) (cf : RCfg) : cfgIs (GF := GF) γ cf ⊢ ⌜cf.Ok⌝ := by
  unfold cfgIs; iintro ⟨-, %h⟩; ipureintro; exact h

end conf

section client
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics] [π : NetProtoGS]
variable [package_sem : rabia.examples.rabianet.Assumptions]
variable [math.rand.Hyps GF]
variable [_root_.Perennial.io.Assumptions] [net.Assumptions] [go.BasicIntoValInj]
variable [sync.Assumptions] [_root_.Perennial.bufio.Assumptions]
variable [tcp_sem : rabia.internal.tcp.Assumptions] [msg_sem : rabia.internal.message.Assumptions]

/-- `Conf`'s points-to, claimed with the machine's package state (`confClaim`). -/
theorem conf_claim (σ : GMap GoString Bool) (E : CoPset) (hE : ↑confN ⊆ E) :
    isPkgInit (PROP := IProp GF) pkg_id.rabia.examples.rabianet ∗
      ownGoState (hG := hG.goose_localGS.goose_go_stateGS) σ ⊢
      |={E}=> (globalAddr rabia.internal.config.Conf ↦ (zeroValDef : rabia.internal.config.Config)) := by
  iintro ⟨#Hpkg, Hσ⟩
  ihave #Hcfg : isPkgInit (PROP := IProp GF) pkg_id.rabia.internal.config $$ []
  · iPkgInit
  ihave #Hcinv : inv confN (confInv (GF := GF) (hG := hG)) $$ []
  · have hcfg : (isPkgInit (PROP := IProp GF) pkg_id.rabia.internal.config : IProp GF) ⊢
        inv confN (confInv (GF := GF) (hG := hG)) := by
      with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.rabia.internal.config
    iapply hcfg $$ Hcfg
  iapply confClaim E hE σ $$ [$Hcinv $Hσ]

end client

end Perennial.rabia.examples.rabianet
