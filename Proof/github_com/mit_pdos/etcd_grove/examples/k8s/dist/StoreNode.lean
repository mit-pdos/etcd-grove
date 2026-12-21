/- Lean-first (no Rocq counterpart).
Proof of `Spec/.../k8s/dist/StoreNode.lean` (K12 S6), at the share `sN` (`StoreNodeShares`).

`StoreNode(w, a, addrs, eps)`: the endpoints rotated by `a` (`client.Rotate`), a kubernetes client of them
(`newKubeClient`; `cmpClient_of_new` gives `k8sClient` at the machine's `distEtcd` and `clientWatchOk` at the
cluster's `Γ.kv`), the store (`etcd3.NewStoreOnly`; when it fails, `StoreNode` returns). `etcd3.Serve.spec` at
the machine's configuration `storeCfgK kc cl K mt lt γh` gives `serveOk` at `cfgWith c0 …` for the late values `v`
each request carries (`storeUpdLate`: `lateOk`'s `kInvD`, moved there by `kInvD_cfgWith`), applied per call; the op
closure is the late store service's far operation by `storeServe_op` at `v` (`svcOp`, `tok := fun _ => threadTok`). Each client `c` with `c mod A = a` gets `remote.Serve` at `addrs[c]` (`sN`'s
`svcAddr`) in a goroutine of its own, whose token is the `go`'s (`wp_fork_tok_body`); then `holdForever`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreNode
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.newKubeClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.holdForever
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.storeClients
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreCodec
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.compacted
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.NewStoreOnly
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Serve
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Rotate
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Serve
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.StoreNodeShares
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorArms
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.MainDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Shares
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net k8s k8s_etcd3 client
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]
variable [e3_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [ks_sem : k8s_io.apiserver.pkg.storage.etcd3.Assumptions]
variable [dc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem' : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [rem_sem : github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [ctx_sem : _root_.Perennial.context.Assumptions]

set_option maxHeartbeats 3200000 in
theorem StoreNode.wp_proof
    (hV : Nonempty (client.WEnv GF))
    (hRot : etcd_dist.Rotate.spec (GF := GF) (hG := hG))
    (wp_newKubeClient : newKubeClient.spec (GF := GF) (hG := hG))
    (wp_NewStoreOnly : k8s_etcd3.NewStoreOnly.spec (GF := GF) (hG := hG))
    (wp_ServeK : k8s_etcd3.Serve.spec (GF := GF) (hG := hG))
    (wp_StoreCodec : StoreCodec.spec (GF := GF) (hG := hG))
    (wp_Serve : ∀ [π : NetProtoGS] [ρ : RemoteGS],
      github_com.mit_pdos.etcd_grove.examples.lib.remote.Serve.spec
        (GF := GF) (hG := hG) (I := Input) (O := SOut))
    (wp_storeClients : storeClients.spec (GF := GF) (hG := hG))
    (wp_holdForever : holdForever.spec (GF := GF) (hG := hG))
    (wp_compacted : compacted.spec (GF := GF) (hG := hG))
    (hl : distEtcd_laws.law (GF := GF) (hG := hG))
    (wp_Watch : ∀ [π : NetProtoGS], etcd_dist.Watch_dist.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty)
    (hSE : storageErrTyOk) :
    StoreNode.spec (GF := GF) (hG := hG) (sN (hG := hG)) := by
  intro π0 w a addrs eps addrsL epsL hok ha0 haA hlen hne
  wp_start as ⟨Htok, #Haddrs, #Heps, #HsN⟩
  iunfold sN at HsN
  icases HsN with ⟨%π, %ρ, %Γ, %kc0, %cl0, %K0, %mt0, %lt0, %γh, %γs, %γsh, %σ₀, %l0,
    %Hpp, #Hms, #Hpfx, #Hlb, #Hsv⟩
  obtain ⟨hauth, hpl, htb, hepl⟩ := Hpp
  -- the table clients' watcher environment's stand-in tag, at mode `off` (`etcd_dist.tableWEnv`)
  imod (auth.modeTag_alloc (GF := GF) auth.AuthMode.off) with ⟨%tg, #Htg⟩
  obtain ⟨hkind, hc0, hw0, ho0, hwo0, hsc1, hsc31, hA1, hAsc, -, -, -⟩ := hok
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, Hrest⟩
  ihave #Prem : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Pdc : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client $$ []
  · iPkgInit
  ihave #Pe3 : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 $$ []
  · iPkgInit
  ihave #Pk3 : isPkgInit (PROP := IProp GF) pkg_id.k8s_io.apiserver.pkg.storage.etcd3 $$ []
  · iPkgInit
  wp_auto
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  wp_apply (hRot (V := GoString) (T := go.string) eps DFrac.discard epsL a) as %out ⟨-, Hout⟩
  · iframe #
    ipureintro; intro _
    refine ⟨ha0, ?_⟩
    have : sint.Z w.apiservers < 2 ^ 31 := by unfold Workload.storeClients at hAsc hsc31; omega
    omega
  imod ownSlice_persist _ _ _ $$ Hout with #Hout
  (try wp_auto)
  wp_apply (wp_newKubeClient out (etcd_dist.rotateL epsL (sint.nat a)) (etcd_dist.tableWEnv Γ (etcd_dist.rotateL epsL (sint.nat a)) tg (Classical.choice hV)) (by omega)
    (etcd_dist.plainEndpoints_rotateL hpl _)) $$ [Hlt] as %kc ⟨Hlt, %cl, #Hkc, #Hnc, #Hnp⟩
  · iframe #; iframe
  ihave #Hms' := membersAt_rotateL Γ epsL (sint.nat a) $$ Hms
  ihave #Hcl1 := cmpClient_of_new hl wp_Watch wp_ErrAny hAs cl (etcd_dist.rotateL epsL (sint.nat a))
    tg (Classical.choice hV) Γ hauth (etcd_dist.plainEndpoints_rotateL hpl _).1 $$ [Hnc Hnp Hms' Htg]
  · iframe #
    isplitl []; iPkgInit
    isplitl []; iPkgInit
    iPkgInit
  icases Hcl1 with ⟨#Hk8, -, -, #Hwo⟩
  ihave #Hcx := client_ctx_field cl _ _ $$ Hnc
  (try wp_auto)
  wp_apply (wp_NewStoreOnly kc cl (distEtcd (etcd_dist.rotateL epsL (sint.nat a)) (etcd_dist.tableWEnv Γ (etcd_dist.rotateL epsL (sint.nat a)) tg (Classical.choice hV)) Γ) γh
    htb) as %s %ok Hres
  · iframe #
  icases Hres with (%Hok | ⟨%Hok, #Hrs, #Hwl, %sp, %mt, %lt, %Hs, #HisS, #HwOk⟩)
  · subst Hok
    (try wp_auto)
    iapply HΦ; itrivial
  subst Hok Hs
  ihave #HwOk' := HwOk $$ Hwo
  ihave #HisS' : k8s.isStore sp (cfgWith (storeCfgK kc0 cl0 K0 mt0 lt0 γh) kc cl
      (distEtcd (etcd_dist.rotateL epsL (sint.nat a)) (etcd_dist.tableWEnv Γ (etcd_dist.rotateL epsL (sint.nat a)) tg (Classical.choice hV)) Γ) mt lt) $$ []
  · rw [← storeCfgK_with]; iexact HisS
  ihave #HwOk'' : storeWatchOk sp (cfgWith (storeCfgK kc0 cl0 K0 mt0 lt0 γh) kc cl
      (distEtcd (etcd_dist.rotateL epsL (sint.nat a)) (etcd_dist.tableWEnv Γ (etcd_dist.rotateL epsL (sint.nat a)) tg (Classical.choice hV)) Γ) mt lt) driverW Γ.kv $$ []
  · rw [← storeCfgK_with]; iexact HwOk'
  -- `Serve.spec` at the late values a request carries (applied per call, in the far operation)
  ihave #HsOkL : (□ ∀ v : StoreLate, lateOk (storeCfgK kc0 cl0 K0 mt0 lt0 γh) γs γsh σ₀ v -∗
      serveOk v.γ sp (cfgWith (storeCfgK kc0 cl0 K0 mt0 lt0 γh) kc cl
      (distEtcd (etcd_dist.rotateL epsL (sint.nat a)) (etcd_dist.tableWEnv Γ (etcd_dist.rotateL epsL (sint.nat a)) tg (Classical.choice hV)) Γ) mt lt) v.g0 : IProp GF) $$ []
  · imodintro
    iintro %v #Hl
    iunfold lateOk at Hl
    icases Hl with ⟨#HkI, -, %hrv⟩
    ihave #HkI' : kInvD v.γ (cfgWith (storeCfgK kc0 cl0 K0 mt0 lt0 γh) kc cl
        (distEtcd (etcd_dist.rotateL epsL (sint.nat a)) (etcd_dist.tableWEnv Γ (etcd_dist.rotateL epsL (sint.nat a)) tg (Classical.choice hV)) Γ) mt lt) v.g0 γs γsh σ₀ $$ []
    · iExactEq HkI
      exact kInvD_cfgWith _ _ _ _ _ _ _ _ _ _ _
    ihave #HsOk := wp_ServeK v.γ sp (cfgWith (storeCfgK kc0 cl0 K0 mt0 lt0 γh) kc cl
        (distEtcd (etcd_dist.rotateL epsL (sint.nat a)) (etcd_dist.tableWEnv Γ (etcd_dist.rotateL epsL (sint.nat a)) tg (Classical.choice hV)) Γ) mt lt) v.g0 Γ.kv γs γsh
        (fun _ => True) σ₀ l0 rfl rfl rfl rfl rfl hAs hSE htb
        trivial (fun _ => trivial) (by simp [distEtcd]) hrv
      $$ Pe3 Pk3 HisS' Hpfx HkI' Hlb Hrs HwOk'' Hwl
    ihave #HsOk2 : serveOk v.γ sp (cfgWith (storeCfgK kc0 cl0 K0 mt0 lt0 γh) kc cl
        (distEtcd (etcd_dist.rotateL epsL (sint.nat a)) (etcd_dist.tableWEnv Γ (etcd_dist.rotateL epsL (sint.nat a)) tg (Classical.choice hV)) Γ) mt lt) v.g0 $$ []
    · iunfold serveOk; iexact HsOk
    iexact HsOk2
  ipersist s
  (try wp_auto)
  ipersist op
  ipersist w
  ihave #Hwf := w
  iStructNamedSuffix Hwf "_w"
  ipersist a
  ipersist addrs
  ihave IL : (∃ k : w64, "c" ∷ c_ptr ↦ k ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ w.storeClients⌝ : IProp GF)
    $$ [c]
  · iexists W64 0; iframe; ipureintro
    exact ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega⟩
  wp_for IL
  wp_apply (wp_storeClients w.val)
  wp_if_destruct
  · have hsc : sint.Z (w.clients + w.watchers) = w.storeClients := by
      unfold Workload.storeClients at hsc31 hsc1 ⊢; word
    have hklt : sint.Z k < w.storeClients := by
      have h1 : decide (sint.Z k < sint.Z (w.clients + w.watchers)) = true := go.intoVal_inj Hif
      rw [← hsc]; exact of_decide_eq_true h1
    (try wp_auto)
    have hA0 : sint.Z w.apiservers ≠ 0 := by omega
    simp only [hA0, ↓reduceIte]
    (try wp_auto)
    wp_if_destruct
    · -- client `k` is this machine's: `go remote.Serve(addrs[k], s, op, StoreCodec(), StoreAttempt)`
      have h2 : sint.Z (BitVec.srem k w.apiservers) = sint.Z k % sint.Z w.apiservers := by
        show BitVec.toInt _ = BitVec.toInt _ % BitVec.toInt _
        rw [BitVec.toInt_srem]; exact Int.tmod_eq_emod_of_nonneg Hk.1
      have hmod : sint.nat k % sint.nat w.apiservers = sint.nat (BitVec.srem k w.apiservers) := by
        show (sint.Z k).toNat % (sint.Z w.apiservers).toNat = (sint.Z (BitVec.srem k w.apiservers)).toNat
        rw [h2, Int.toNat_emod Hk.1 (by omega)]
      ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
      have hkn : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg Hk.1
      have hal2 : ((sint.nat addrs.len : Nat) : Int) = sint.Z addrs.len := Int.toNat_of_nonneg Hal.2
      obtain ⟨ad, had⟩ : ∃ ad, addrsL[sint.nat k]? = some ad :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z addrs.len := ⟨Hk.1, by omega⟩
      simp only [hb, _root_.and_self, ↓reduceIte]
      wp_apply (wp_load_slice_index addrs (sint.Z k) addrsL DFrac.discard ad Hk.1) $$ [] as -
      · iframe #; ipureintro; exact had
      (try wp_auto)
      wp_apply (wp_StoreCodec (storeUpdLate (storeCfgK kc0 cl0 K0 mt0 lt0 γh) γs γsh σ₀)) as %cd #Hcd
      (try wp_auto)
      have hca := And.intro hmod had
      ihave #Had := Hsv $$ %(sint.nat k) %ad %hca
      wp_apply wp_fork_tok_body $$ []
      · iintro Htk
        wp_apply (wp_Serve (π := π) (ρ := ρ)
          (storeSvcLate (storeCfgK kc0 cl0 K0 mt0 lt0 γh) γs γsh σ₀).toRSvc ad _ _ cd _ (fun _ => threadTok))
          $$ [Htk] as Hf
        · iframe #
          isplitr
          · iunfold doCodecOk at Hcd
            icases Hcd with ⟨#Hw, -⟩
            iexact Hw
          isplitr
          · iunfold svcOp
            dsimp only [storeSvcLate, storeSvc]
            iintro %sys %x %i %Φs !> %Φr ⟨Htt, %Hx, Hu, -⟩ HΦr
            subst Hx
            (try wp_auto)
            -- the request's late values `v`, and `Serve.spec` at them
            iunfold storeUpdLate at Hu
            icases Hu with ⟨%v, #Hl, Hu⟩
            ihave #HsOk2 := HsOkL $$ %v Hl
            ihave #Hop := storeServe_op wp_compacted v.γ v.γl v.γp v.g0 (storeCfgK kc0 cl0 K0 mt0 lt0 γh) kc cl _ mt lt
              (storeSvcLate (storeCfgK kc0 cl0 K0 mt0 lt0 γh) γs γsh σ₀).upd sp i Φs $$ Hpkg HsOk2
            wp_apply Hop $$ [Htt Hu] as %y ⟨Htt, %o, Hov, HΦo⟩
            · iframe
            (try wp_auto)
            iapply HΦr
            iframe Htt
            ileft
            iexists o
            iframe HΦo
            iexact Hov
          iexact Htk
        iexfalso; iexact Hf
      (try wp_auto)
      wp_for_post
      iframe
      iexists (k + W64 1)
      iframe
      ipureintro
      constructor <;> word
    · (try wp_auto)
      wp_for_post
      iframe
      iexists (k + W64 1)
      iframe
      ipureintro
      constructor <;> word
  · have h1 : decide (sint.Z k < sint.Z (w.clients + w.watchers)) = false := by
      cases h : decide (sint.Z k < sint.Z (w.clients + w.watchers))
      · rfl
      · rw [h] at Hif; exact absurd rfl Hif
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_apply wp_holdForever as Hf
    iexfalso; iexact Hf

end proof

end k8s_dist
end EtcdGrove
end Perennial
