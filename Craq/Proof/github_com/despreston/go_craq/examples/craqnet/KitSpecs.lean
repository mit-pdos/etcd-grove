/-
The craq kit's specs (kit.go's `Client`, `Orch`, `Server`, and the `awaitConf`/`configure` specs
their proofs take), the vocabulary they share (`cfgKit`, the machine's fresh codec registry
`codecFresh`, the store's inputs' and outputs' `Pos.Countable`), and `Register()`'s proof
(`wp_Register`). A defs module: `ClientProof.lean` and `ServerProof.lean` prove the specs,
`Mains.lean` and the top level use them.
-/
module

public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.KitDefs
public import Craq.Proof.github_com.despreston.go_craq.examples.craqnet.ConfProof
public import Net.Proof.net.http.MuxDefs
public import Craq.Proof.github_com.despreston.go_craq.Craq.Specs
public import Craq.Proof.github_com.despreston.go_craq.Craq.Netrpc.New
public import Net.Spec.net.rpc.SetCodec
public import Craq.Proof.github_com.despreston.go_craq.Craq.Netrpc.Bindings
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Check
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.ServeClient
public import Perennial.Golang.Theory.Chan.Idioms.Bag

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

namespace github_com.despreston.go_craq.examples.craqnet

open EtcdGrove github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.despreston.go_craq github_com.despreston.go_craq.netrpcP

attribute [local instance] GooseGlobalGS.gooseInvGS

/-- An input's code. -/
def kinCode (i : KIn) : Bool × GoString × GoString :=
  match i with
  | ⟨.get k, _⟩ => (false, k, [])
  | ⟨.put k x, _⟩ => (true, k, x)

/-- The store's inputs' `Pos.Countable` (remote's slots keep them in ghost state). -/
instance KIn_countable : Pos.Countable KIn :=
  .ofInjective (fun i => Pos.Countable.encode (kinCode i)) (fun a b h => by
    have h := Pos.encode_inj h
    obtain ⟨a | ⟨a1, a2⟩, ha⟩ := a <;> obtain ⟨b | ⟨b1, b2⟩, hb⟩ := b <;>
      simp only [kinCode, Prod.mk.injEq] at h
    · obtain ⟨-, rfl, -⟩ := h; rfl
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · obtain ⟨-, rfl, rfl⟩ := h; rfl)

/-- An output's code. -/
def koutCode : KOut → Option (Option GoString)
  | .got v => some (v.map Subtype.val)
  | .bad => none

/-- The store's outputs' `Pos.Countable`. -/
instance KOut_countable : Pos.Countable KOut :=
  .ofInjective (fun o => Pos.Countable.encode (koutCode o)) (fun a b h => by
    have h := Pos.encode_inj h
    rcases a with (_ | ⟨a, ha⟩) | _ <;> rcases b with (_ | ⟨b, hb⟩) | _ <;>
      simp_all [koutCode])

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem' : github_com.despreston.go_craq.examples.craqnet.Assumptions]
variable [store.Assumptions] [store.kv.Assumptions] [transport.Assumptions]
variable [transport.netrpc.Assumptions] [node.Assumptions] [coordinator.Assumptions]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [bvi : go.BasicIntoValInj]

local notation "kpkg" => pkg_id.github_com.despreston.go_craq.examples.craqnet

set_option goose.wp.extras true


/-- The run's configuration as the deployment gives it: the coordinator at its address, the chain
every chain machine's net/rpc address, in the deployment's order. -/
def cfgOf [craq_dist.DeployCfg] (cfg : Cfg GF) : Prop :=
  cfg.cAddr = craq_dist.DeployCfg.cfgD.coordinator ∧ cfg.chain = craq_dist.DeployCfg.cfgD.chain

/-- A machine's codec registry at its initial state (net/rpc's initialization's; open point). -/
def codecFresh : IProp GF :=
  iprop(sync.isMutex (globalAddr net.rpc.codecMu) net.rpc.codecInv ∗ net.rpc.codecUnset)

/-- `Register()`: the kit's codec registered. -/
theorem wp_Register (wp_SetCodec : net.rpc.SetCodec.spec (GF := GF) (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ codecFresh }}
      (App (Val (@! github_com.despreston.go_craq.examples.craqnet.Register)) (Val #()))
    {{ RET #(); net.rpc.codecSet craqCodec }} := by
  unfold codecFresh
  wp_start as ⟨#Hmu, Hun⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$a0»
  ipersist «$a0»
  wp_apply wp_SetCodec craqCodec _ $$ [Hun]
  · isplitr
    · iexact Hmu
    isplitl [Hun]
    · iexact Hun
    isplitr
    · unfold net.rpc.codecIs
      iexists _
      iframe «$a0»
      isplitr
      · iapply craqCodec_encOk
      isplitr
      · iapply craqCodec_decOk
      · iapply craqCodec_rcvOk
    · ipureintro; exact Hnn
  iintro #Hcs
  wp_auto
  iapply HΦ
  iexact Hcs

/-- `awaitConf(a, n, ch)`'s spec (ConfProof.lean's `wp_awaitConf`, there from the net specs). -/
abbrev awaitConf.spec : Prop :=
  ∀ (a : GoString) (n : w64) (γch : ChanNames) (ch : Loc),
    {{ isPkgInit (PROP := IProp GF) kpkg ∗
        addrProto (Gg := hG.goose_globalGS) a confProto confProto ∗
        isChanBag γch ch (V := msg) (msgOk (hG := hG) (uint.nat n)) }}
      (App (App (App (Val (@! github_com.despreston.go_craq.examples.craqnet.awaitConf)) (Val #a))
        (Val #n)) (Val #ch))
    {{ RET #(); False }}

/-- `configure(d, conf, rs)`'s spec (ConfProof.lean's `wp_configure`, there from the net specs). -/
abbrev configure.spec : Prop :=
  ∀ (v : Deployment) (D : craq_dist.Deployment) (n : Nat) (conf : Conf) (rs : GoSlice)
    (rl : List removal) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) kpkg ∗ craq_dist.deployRepr v D ∗ rs ↦*{dq} rl ∗
        ⌜confOk n conf ∧ rl.length ≤ 2⌝ ∗
        [∗list] a ∈ D.cfgAddrs, addrProto (Gg := hG.goose_globalGS) a confProto confProto }}
      (App (App (App (Val (@! github_com.despreston.go_craq.examples.craqnet.configure)) (Val #v))
        (Val #conf)) (Val #rs))
    {{ RET #(); rs ↦*{dq} rl }}

/-- **Finding F2's resources** (#24: net/rpc's initialization returns a per-machine resource once,
like gryff's replicas' `wp_initialize'_own`): a machine's boot resources, made by its program's
initialization (`BootLinked.lean`, from Net's first runs of net/http's and net/rpc's
initializers): the codec registry at its initial state (`codecFresh`), net/rpc's package
variables as its server and clients read them (`srvEnv`: `cliEnv`'s and `invalidRequest`;
`connected`, the status `DialHTTPPath` expects and `ServeHTTP` writes), net/http's (`httpEnv`, what
`http.ReadResponse` reads in `DialHTTPPath`), `DefaultServeMux` with nothing registered (`muxOwner
[]`, net/http's; H4), and net/rpc's `DefaultServer` with an owned, empty registry
(`defaultSrvFresh`: what the initializer's `DefaultServer = NewServer()` makes). -/
def rpcBootRes : IProp GF :=
  iprop(codecFresh ∗ net.rpc.srvEnv ∗ net.http.httpEnv ∗
    globalAddr net.rpc.connected ↦□ net.rpc.connectedStatus ∗ muxOwner [] ∗ defaultSrvFresh ∗
    net.http.httpSrvEnv (GF := GF))

end proof

end github_com.despreston.go_craq.examples.craqnet
end Perennial
