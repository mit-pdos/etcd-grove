/-
Lean-first (no Rocq counterpart).
# k8s-dist K12b-12: a store API server machine's share (S6, `notes/k8s-dist-k12-scope.md`, "K12b-10 plan" (b))

What `StoreNode.spec sN` is instantiated at. Persistent: every machine and every `remote.Serve` goroutine
reuses it. `sN w a addrsL epsL` (API server machine `a`, `StoreNode`): at some net and remote ghost names
(`π`, `ρ`), an auth-off cluster view `Γ` whose members are at the endpoints `epsL` (`membersAt`,
`plainEndpoints`: the machine's `kubernetes.New` of `Rotate(epsL, a)`, as the compactor's `cmpClient_of_new`),
and the store's pieces `Serve.spec` takes that do not depend on the machine (`StoreShares`, `cfgWith`) and are known
at the start: at the orchestrator's configuration `c0 := storeCfgK kc0 cl0 K0 mt0 lt0 γh`, the cluster's prefix
history `kvPfxHP Γ.kv regP γs (fun _ => True) γsh σ₀` and a lower bound `monoListLbOwn γsh l0` of its changes; and,
for each client `c` the machine serves (`c mod A = a`, `A` the API server count), the **late** store service at
`addrsL[c]` (`svcAddr`, `remote.Serve`'s): `storeSvcLate c0 γs γsh σ₀`, whose slot update `storeUpdLate` carries
the store's late values `v : StoreLate` (ghost names `γ γl γp`, seeded state `g0`, known only after the
orchestrator's seeds ran: D1 of `notes/k8s-dist-k12-scope.md`, "K12 S1", option L1, K12b-15) with their facts
`lateOk` (the store's invariant `kInvD`, `pendCtxD`, `g0`'s floor below its history), in front of `storeUpdD` at
`v` (what `storeServe_op` runs, after `Serve.spec` is applied at `v`). `storeDoOk_of_DoLate` (`_of_StoreCodecLate`)
gives the orchestrator's `storeDoOk` at the late service from `lateOk` of the `v` it chose. Pure: `threadBound GF ≤ 2 ^ 30 - 1` (`Serve.spec`'s and
`NewStoreOnly.spec`'s), and fewer than `2 ^ 32` endpoints (`client.Rotate`'s premise; K12b-13, as `cN`'s).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreFar
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreDoOk
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DispatchDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S2Interim

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI k8s k8s_etcd3 Net
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section shares
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

/-- The store's late values (D1 of `notes/k8s-dist-k12-scope.md`, "K12 S1"): its ghost names and its seeded state,
known only after the orchestrator's seeds ran. -/
structure StoreLate where
  γ : KNames
  γl : GName
  γp : GName
  g0 : HSt

/-- The late values' persistent facts at the orchestrator's configuration `c0` and the start's prefix names
`γs γsh σ₀`: the store's invariant, the pending context and `g0`'s floor below its history. -/
def lateOk (c0 : StoreCfg GF DObj) (γs γsh : GName) (σ₀ : KVState) (v : StoreLate) : IProp GF :=
  iprop(kInvD v.γ c0 v.g0 γs γsh σ₀ ∗ pendCtxD v.γ v.γl v.γp v.g0 ∗ ⌜uint.nat v.g0.st.rv ≤ v.g0.hist.length⌝)

instance lateOk_persistent (c0 : StoreCfg GF DObj) (γs γsh : GName) (σ₀ : KVState) (v : StoreLate) :
    Persistent (lateOk (hG := hG) c0 γs γsh σ₀ v) := by
  unfold lateOk; infer_instance

/-- **The late slot update** (D1's L1): `storeUpdD` at late values `v` the dialer chooses per call, with their facts;
the server side's facts are the heap-free `srvFacts` (K12b-30, R1: the registered service reads no machine's memory). -/
def storeUpdLate (c0 : StoreCfg GF DObj) (γs γsh : GName) (σ₀ : KVState) (x : Input) (Φ : SOut → IProp GF) :
    IProp GF :=
  iprop(∃ v : StoreLate, □ lateOk c0 γs γsh σ₀ v ∗
    storeUpdD v.γ v.γl v.γp v.g0 (fun x o => iprop(∃ oc, srvFacts c0 v.g0 x oc o)) (storeInOk c0 v.g0)
      (srvFacts c0 v.g0) x Φ)

/-- The store service with the late slot update (what every store address serves). -/
abbrev storeSvcLate (c0 : StoreCfg GF DObj) (γs γsh : GName) (σ₀ : KVState) : DoSvc GF Input SOut :=
  storeSvc (storeUpdLate c0 γs γsh σ₀)

section late
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]

/-- **The API servers' contract at the late service**: `storeDoOk_of_Do_upd` at late values `v` (the dialer's). -/
theorem storeDoOk_of_DoLate (wp_Do : Do.spec_svc (GF := GF) (hG := hG) (I := Input) (O := SOut))
    (c0 : StoreCfg GF DObj) (γs γsh : GName) (σ₀ : KVState) (v : StoreLate) (addrsL : List GoString)
    (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec)
    (Hbud : ∀ a ∈ addrsL, ρ.bud a = none) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote -∗
      mapCtx (Gg := hG.goose_globalGS) (I := Input) -∗
      ([∗list] a ∈ addrsL, svcAddr (Gg := hG.goose_globalGS) (storeSvcLate c0 γs γsh σ₀).toRSvc a) -∗
      lateOk c0 γs γsh σ₀ v -∗
      doCodecOk (hG := hG) (storeSvcLate c0 γs γsh σ₀) cd -∗
      storeDoOk c0 v.g0 (pendDLib v.γl v.g0) pendDE addrsL cd := by
  iintro #Hinit #Hm #Has #Hl #Hcd
  ihave #Hl' := Hl
  iunfold lateOk at Hl'
  icases Hl' with ⟨-, #Hinv, -⟩
  iapply (storeDoOk_of_Do_upd wp_Do c0 v.g0 v.γ v.γl v.γp addrsL cd
    (fun x o => iprop(∃ oc, srvFacts c0 v.g0 x oc o)) (srvFacts c0 v.g0) (storeUpdLate c0 γs γsh σ₀)
    (fun x oc o => srvFacts_soFacts c0 v.g0 x oc o)
    (fun x o => by iintro ⟨%oc, H⟩; iapply srvFacts_unk c0 v.g0 x oc o $$ H) Hbud) $$ Hinit Hm Has Hinv Hcd
  imodintro
  iintro %i %Φ H
  iunfold storeUpdLate
  iexists v
  iframe H
  imodintro; iexact Hl

/-- **The contract for `StoreCodec()`'s codec at the late service** (`storeDoOk_of_DoLate`). -/
theorem storeDoOk_of_StoreCodecLate [github_com.mit_pdos.etcd_grove.examples.k8s.dist.Assumptions]
    (wp_Do : Do.spec_svc (GF := GF) (hG := hG) (I := Input) (O := SOut))
    (wp_StoreCodec : StoreCodec.spec (GF := GF) (hG := hG))
    (c0 : StoreCfg GF DObj) (γs γsh : GName) (σ₀ : KVState) (v : StoreLate) (addrsL : List GoString)
    (Hbud : ∀ a ∈ addrsL, ρ.bud a = none) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote ∗
        mapCtx (Gg := hG.goose_globalGS) (I := Input) ∗
        ([∗list] a ∈ addrsL, svcAddr (Gg := hG.goose_globalGS) (storeSvcLate c0 γs γsh σ₀).toRSvc a) ∗
        lateOk c0 γs γsh σ₀ v }}
      (App (Val (@! github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCodec)) (Val #()))
    {{ (cd : github_com.mit_pdos.etcd_grove.examples.lib.remote.Codec), RET #cd;
        storeDoOk c0 v.g0 (pendDLib v.γl v.g0) pendDE addrsL cd }} := by
  iintro %Φ ⟨#Hinitd, #Hinit, #Hm, #Has, #Hl⟩ HΦ
  wp_apply wp_StoreCodec (storeUpdLate c0 γs γsh σ₀) as %cd #Hcd
  iapply HΦ
  iapply (storeDoOk_of_DoLate wp_Do c0 γs γsh σ₀ v addrsL cd Hbud) $$ Hinit Hm Has Hl Hcd

end late

/-- **A store API server machine's share** (see the file header). -/
def sN (w : Workload) (a : w64) (addrsL epsL : List GoString) : IProp GF :=
  iprop(□ (∃ (π : NetProtoGS) (ρ : RemoteGS) (Γ : etcd_dist.DistView)
      (kc0 cl0 : Loc) (K0 : K8sEtcd GF) (mt0 lt0 : Loc) (γh γs γsh : GName) (σ₀ : KVState)
      (l0 : List (List mvcc.Change)),
      ⌜Γ.auth = false ∧ plainEndpoints epsL ∧ threadBound GF ≤ 2 ^ 30 - 1 ∧ epsL.length < 2 ^ 32⌝ ∗
      etcd_dist.membersAt (Gg := hG.goose_globalGS) epsL Γ ∗
      etcd_dist.kvPfxHP Γ.kv regP γs (fun _ => True) γsh σ₀ ∗ monoListLbOwn γsh l0 ∗
      (∀ (c : Nat) (ad : GoString), ⌜c % sint.nat w.apiservers = sint.nat a ∧ addrsL[c]? = some ad⌝ →
        svcAddr (Gg := hG.goose_globalGS)
          (storeSvcLate (storeCfgK kc0 cl0 K0 mt0 lt0 γh) γs γsh σ₀).toRSvc ad)))

instance sN_persistent (w : Workload) (a : w64) (addrsL epsL : List GoString) :
    Persistent (sN (hG := hG) w a addrsL epsL) := by
  unfold sN; infer_instance

end shares

end k8s_dist
end EtcdGrove
end Perennial
