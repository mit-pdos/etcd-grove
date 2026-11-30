/-
Proof of `Spec/.../k8s/dist/CompactorNode.lean` (K12 S7 P4). Lean-first (no Rocq counterpart).

`CompactorNode(c, addr, eps)`: per arm the client(s) by `ConnectRetry` (`cmpClient_of_new`, at the share's
view), the op as the compactor service's report loop (`reportOp_svcOp`, `tok sys := levelTok 0`), then
`remote.Serve`. The shared arm's goroutines get their tokens from the `go` itself (`wp_fork_level0`) and
join on the wait group by `sync.join` (`Add`'s counter is below `SharedServers`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorNode
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.compactorCodec
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ConnectRetry
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Rotate
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.WriterAt
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Sample
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.NewOwn
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.NewShared
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Serve
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorShares
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Shares
public import Perennial.Proof.sync.Results
public import Perennial.Proof.sync.Link
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net k8s client
open go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]
variable [dc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem' : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [rem_sem : github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]
variable [ctx_sem : _root_.Perennial.context.Assumptions]

/-- A one-element sub-slice's first element is the slice's element at the sub-slice's start. -/
theorem sliceIndexRef_slice0 {V : Type} (s : GoSlice) (lo hi : w64) :
    sliceIndexRef V 0 (slice.slice s V lo hi) = sliceIndexRef V (sint.Z lo) s := by
  simp only [slice.slice, sliceIndexRef]
  rw [go.arrayIndexRef_0]

/-- The shared arm's goroutine `j`'s result, handed to `Done`: its cell (the `j`-th element of `ls`, as a
one-element sub-slice) holds a log `LogOk` and `LogShape`. -/
def cellRes (ls : GoSlice) (j : Nat) : IProp GF :=
  iprop(∃ (v : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log) (m : k8s_compactor.LogM),
    slice.slice ls github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log (W64 ((j : Nat) : Int)) (W64 (((j : Nat) : Int) + 1)) ↦*□ ([v] : List github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log) ∗ k8s_compactor.logAt (hG := hG) v m ∗
      ⌜k8s_compactor.LogOk m ∧ k8s_compactor.LogShape m⌝)

/-- `WriteKeyShared` is under the writer's prefix. -/
theorem cwP_writeKeyShared : cwP <+: go!"/k8sdist-compactor/w" :=
  ⟨go!"w", by
    unfold cwP
    rfl⟩

/-- The members' address facts at a rotation of their addresses. -/
theorem membersAt_rotateL [NetProtoGS] (Γ : etcd_dist.DistView) (eps : List GoString) (i : Nat) :
    etcd_dist.membersAt (Gg := hG.goose_globalGS) eps Γ ⊢
      etcd_dist.membersAt (Gg := hG.goose_globalGS) (etcd_dist.rotateL eps i) Γ := by
  unfold etcd_dist.membersAt
  refine intuitionistically_of_intuitionistic.2.trans (BigSepL.bigSepL_intro fun k x hx => ?_)
  obtain ⟨j, hj⟩ := List.getElem?_of_mem (etcd_dist.mem_rotateL (List.mem_of_getElem? hx))
  exact intuitionistically_elim.trans (BigSepL.bigSepL_lookup hj)

set_option maxHeartbeats 3200000 in
theorem CompactorNode.wp_proof
    (hV : Nonempty (client.WEnv GF))
    (wp_ConnectRetry : ∀ [π : NetProtoGS], etcd_dist_client.ConnectRetry.spec (GF := GF) (hG := hG))
    (hRot : etcd_dist.Rotate.spec (GF := GF) (hG := hG))
    (wp_WriterAt : k8s_compactor.WriterAt.spec (GF := GF) (hG := hG))
    (wp_Sample : k8s_compactor.Sample.spec (GF := GF) (hG := hG))
    (wp_NewOwn : k8s_compactor.NewOwn.spec (GF := GF) (hG := hG))
    (wp_NewShared : k8s_compactor.NewShared.spec (GF := GF) (hG := hG))
    (wp_compactorCodec : compactorCodec.spec (GF := GF) (hG := hG))
    (wp_Serve : ∀ [π : NetProtoGS] [ρ : RemoteGS],
      github_com.mit_pdos.etcd_grove.examples.lib.remote.Serve.spec
        (GF := GF) (hG := hG) (I := Nat) (O := List k8s_compactor.LogM))
    (hl : distEtcd_laws.law (GF := GF) (hG := hG))
    (wp_Watch : ∀ [π : NetProtoGS], etcd_dist.Watch_dist.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    CompactorNode.spec (GF := GF) (hG := hG) (cN (hG := hG)) := by
  intro π0 c addr eps addrsL epsL h0 hlt haddr hne
  wp_start as ⟨Htok, #Heps, #HcN⟩
  iunfold cN at HcN
  icases HcN with ⟨%π, %ρ, %Γ, %γr, %Hpp, #Haddr, #Hms, #HkvI, #Hw, #Hcs, #Hep⟩
  obtain ⟨hauth, hcmp, hcret, hpl, htb, hlen⟩ := Hpp
  icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨Hlt, Hrest⟩
  ihave #Prem : isPkgInit (PROP := IProp GF)
      pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  wp_auto
  wp_if_destruct
  · -- the writer: one client, the op `WriterAt(cli, WriteKeyShared)` answering no logs
    have hc0 : c = W64 0 := of_decide_eq_true Hif.symm
    wp_apply (wp_ConnectRetry eps epsL (Classical.choice hV) htb hpl) $$ [Hlt]
      as %cl ⟨Hlt, #Hnc, #Hnp, -⟩
    · iframe #; iframe
    ihave #Hcl1 := cmpClient_of_new hl wp_Watch wp_ErrAny hAs cl epsL (Classical.choice hV) Γ hauth
      $$ [Hnc Hnp Hms]
    · iframe #
      isplitl []; iPkgInit
      isplitl []; iPkgInit
      iPkgInit
    icases Hcl1 with ⟨#Hk8, #Hok, #Hnr, #Hwo⟩
    ihave #Hws := Hw $$ %hc0
    icases Hws with ⟨%γw, #Hws⟩
    ihave #Pcmp : isPkgInit (PROP := IProp GF)
        pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.compactor $$ []
    · iPkgInit
    ipersist cli
    simp only [dist.writerAttempt]
    (try wp_auto)
    wp_apply wp_compactorCodec as %cd #Hcd
    (try wp_auto)
    wp_apply (wp_Serve (π := π) (ρ := ρ) (compSvc (hG := hG)) addr _ _ cd _ (fun _ => levelTok 0))
      $$ [Hlt] as Hf
    · iframe #
      isplitr
      · rw [← svcAddr_compSvc]; iapply Haddr; ipureintro; exact haddr
      isplitr
      · iapply reportOp_svcOp
        unfold reportOp
        iintro %sys %x %iv !> %Φr ⟨Hlt, -⟩ HΦr
        (try wp_auto)
        wp_apply (wp_WriterAt cl _ Γ.kv Γ.kv γw (kvSame_refl _) cwP_writeKeyShared (by decide))
          $$ [Hlt] as Hlt
        · iframe #; iframe
        (try wp_auto)
        wp_apply wp_slice_literal
        (try wp_auto)
        try (isplitr; (ipureintro; rfl))
        iintro %sl ⟨Hsl, -⟩
        simp only [go.arrayLiteralSize, List.foldl]
        imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
        (try wp_auto)
        icases Hlt with ⟨Hlt, -⟩
        iapply HΦr
        iframe Hlt
        iexists []
        isplitl
        · iunfold compWire
          iexists (slice.mk sl (W64 (max (max 0 0) 0)) (W64 (max (max 0 0) 0))), []
          isplitl []
          · ipureintro; exact ⟨rfl, logsBytes_length_lt _ (by simp) (by simp)⟩
          isplitl []
          · iExactEq Hsl; rfl
          iapply BigSepL2.bigSepL2_nil.2
          iempintro
        unfold compQ
        ipureintro; simp
      iexact Hlt
    iexfalso; iexact Hf
  wp_if_destruct
  · -- an API server with its own compactor: one client, of the endpoints rotated by `c`
    have hc1 : 1 ≤ sint.Z c := by
      have := Hif; have : c ≠ W64 0 := by intro h; simp_all
      word
    ihave %Hel := ownSlice_len _ _ _ $$ Heps
    wp_apply (hRot (V := GoString) (T := go.string) eps DFrac.discard epsL c) as %out ⟨-, Hout⟩
    · iframe #
      ipureintro; intro _
      refine ⟨h0, ?_⟩
      unfold compactorMachines at hlt; push_cast at hlt; omega
    imod ownSlice_persist _ _ _ $$ Hout with #Hout
    (try wp_auto)
    wp_apply (wp_ConnectRetry out (etcd_dist.rotateL epsL (sint.nat c)) (Classical.choice hV) htb
      (etcd_dist.plainEndpoints_rotateL hpl _)) $$ [Hlt] as %cl ⟨Hlt, #Hnc, #Hnp, -⟩
    · iframe #; iframe
    ihave #Hms' := membersAt_rotateL Γ epsL (sint.nat c) $$ Hms
    ihave #Hcl1 := cmpClient_of_new hl wp_Watch wp_ErrAny hAs cl (etcd_dist.rotateL epsL (sint.nat c))
      (Classical.choice hV) Γ hauth $$ [Hnc Hnp Hms']
    · iframe #
      isplitl []; iPkgInit
      isplitl []; iPkgInit
      iPkgInit
    icases Hcl1 with ⟨#Hk8, #Hok, #Hnr, #Hwo⟩
    ihave #Hcs1 := Hcs $$ %hc1
    icases Hcs1 with ⟨%γ, #Hcs1⟩
    ihave #Pcmp : isPkgInit (PROP := IProp GF)
        pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.compactor $$ []
    · iPkgInit
    ipersist cli
    simp only [dist.apiserverAttempt]
    (try wp_auto)
    wp_apply wp_compactorCodec as %cd #Hcd
    (try wp_auto)
    wp_apply (wp_Serve (π := π) (ρ := ρ) (compSvc (hG := hG)) addr _ _ cd _ (fun _ => levelTok 0))
      $$ [Hlt] as Hf
    · iframe #
      isplitr
      · rw [← svcAddr_compSvc]; iapply Haddr; ipureintro; exact haddr
      isplitr
      · iapply reportOp_svcOp
        unfold reportOp
        iintro %sys %x %iv !> %Φr ⟨Hlt, -⟩ HΦr
        (try wp_auto)
        wp_apply (wp_NewOwn cl (distEtcd (etcd_dist.rotateL epsL (sint.nat c)) (Classical.choice hV) Γ) Γ.kv γ
          (distEtcd_kvSame _ _ _) hcmp hcret) as %c' %γc ⟨Hic, Hlb⟩
        · iframe #
        (try wp_auto)
        wp_apply (wp_Sample cl γr Γ.kv Γ.kv γ c' cl γc (kvSame_refl _)) $$ [Hlt Hic Hlb]
          as %v ⟨Hlt, %m, #Hv, %Hm⟩
        · iframe #; iframe
        (try wp_auto)
        wp_apply wp_slice_literal
        (try wp_auto)
        try (isplitr; (ipureintro; rfl))
        iintro %sl ⟨Hsl, -⟩
        simp only [go.arrayLiteralSize, List.foldl]
        imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
        (try wp_auto)
        iapply HΦr
        iframe Hlt
        iexists [m]
        isplitl
        · iunfold compWire
          iexists (slice.mk sl (W64 (max (max (0 + 1) 0) 0)) (W64 (max (max (0 + 1) 0) 0))), [v]
          isplitl []
          · ipureintro
            exact ⟨rfl, logsBytes_length_lt _ (fun l hl => by simp at hl; subst hl; exact Hm) (by simp)⟩
          isplitl []
          · iExactEq Hsl; rfl
          iapply BigSepL2.bigSepL2_cons.2
          iframe #
          iapply BigSepL2.bigSepL2_nil.2
          iempintro
        unfold compQ
        ipureintro; simpa using Hm.1
      iexact Hlt
    iexfalso; iexact Hf
  -- the shared compactor's machine: `SharedServers` clients, each of the share's view
  have hc4 : sint.Z c = (compactorMachines : Int) - 1 := by
    unfold compactorMachines at hlt ⊢; have := Hif; simp at this; push_cast at hlt ⊢; word
  ihave %Hel := ownSlice_len _ _ _ $$ Heps
  ihave Hnil := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := Loc) (GF := GF)
  ihave IH : (∃ (k : w64) (cs : GoSlice) (clL : List Loc),
      "i" ∷ i_ptr ↦ k ∗ "clis" ∷ clis_ptr ↦ cs ∗ "Hsl" ∷ cs ↦* clL ∗
      "Hscap" ∷ ownSliceCap Loc cs (DFrac.own 1) ∗ "Hlt" ∷ levelTok 0 ∗
      "#Hcl" ∷ □ ([∗list] cl ∈ clL, k8sClient (distEtcd epsL (Classical.choice hV) Γ) cl ∗
        clientKvOk cl Γ.kv ∗ clientKvOkNR cl Γ.kv ∗ clientWatchOk cl Γ.kv) ∗
      "%Hk" ∷ ⌜clL.length = sint.nat k ∧ 0 ≤ sint.Z k ∧ sint.Z k ≤ 2⌝ : IProp GF)
    $$ [i clis Hnil Hcap Hlt]
  · iexists W64 0, slice.nil, []
    iframe
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap
    isplitr
    · imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
    ipureintro; decide
  wp_for IH
  wp_if_destruct
  · wp_apply (wp_ConnectRetry eps epsL (Classical.choice hV) htb hpl) $$ [Hlt]
      as %cl ⟨Hlt, #Hnc, #Hnp, -⟩
    · iframe #; iframe
    ihave #Hcl1 := cmpClient_of_new hl wp_Watch wp_ErrAny hAs cl epsL (Classical.choice hV) Γ hauth
      $$ [Hnc Hnp Hms]
    · iframe #
      isplitl []; iPkgInit
      isplitl []; iPkgInit
      iPkgInit
    wp_apply wp_slice_literal (V := Loc) (t := go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty) (l := [cl])
    isplitr
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    wp_auto
    wp_apply (wp_slice_append (V := Loc) _ clL _ [cl] _) $$ [$Hsl $Hscap $Hl1]
      as %ns ⟨Hns, Hncap, -⟩
    wp_for_post
    iframe
    iexists (k + W64 1), ns, (clL ++ [cl])
    iframe
    isplitr
    · imodintro
      iapply BigSepL.bigSepL_snoc.2
      iframe #
    ipureintro
    have : sint.Z k < 2 := by have := Hif; word
    refine ⟨by simp [Hk.1]; word, by word, by word⟩
  -- the loop's end: two clients
  have hk2 : sint.Z k = 2 := by have := Hif; word
  have hcl2 : clL.length = 2 := by rw [Hk.1]; word
  ipersist clis
  ipersist Hsl
  ihave %Hcsl := ownSlice_len _ _ _ $$ Hsl
  simp only [dist.apiserverAttempt]
  (try wp_auto)
  wp_apply wp_compactorCodec as %cd #Hcd
  (try wp_auto)
  wp_apply (wp_Serve (π := π) (ρ := ρ) (compSvc (hG := hG)) addr _ _ cd _ (fun _ => levelTok 0))
    $$ [Hlt] as Hf
  · iframe #
    isplitr
    · rw [← svcAddr_compSvc]; iapply Haddr; ipureintro; exact haddr
    isplitr
    · iapply reportOp_svcOp
      unfold reportOp
      iintro %sys %x %iv !> %Φr ⟨Hlt, Hxp⟩ HΦr
      icases Hxp with ⟨Hx, -⟩
      iunfold compWire at Hx
      icases Hx with %Hx
      subst Hx
      (try wp_auto)
      wp_apply (wp_slice_make2 (V := compactor.Log) cs.len) as %ls ⟨Hls, -⟩
      · ipureintro; exact Hcsl.2
      ihave %Hlsl := ownSlice_len _ _ _ $$ Hls
      ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
      · iPkgInit
      (try wp_auto)
      have hcs2 : sint.nat cs.len = 2 := by rw [← Hcsl.1, hcl2]
      have hls2 : ls.len = W64 2 := by
        have h1 := Hlsl.1; rw [List.length_replicate, hcs2] at h1; have h2 := Hlsl.2; word
      rw [hcs2]
      -- the two cells
      icases (ownSlice_split_all (W64 1) ls _ _ ⟨by decide, by rw [hls2]; decide⟩).1 $$ Hls
        with ⟨Hc0, Hc1⟩
      rw [hls2]
      ihave Hcells : ([∗list] j ∈ List.range' (sint.nat (W64 0)) (2 - sint.nat (W64 0)),
          slice.slice ls github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log (W64 ((j : Nat) : Int)) (W64 (((j : Nat) : Int) + 1)) ↦* [zero_val github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log] : IProp GF)
        $$ [Hc0 Hc1]
      · rw [show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero, show List.range' 0 2 = [0, 1] from rfl,
          show List.take (sint.nat (W64 1)) (List.replicate 2
            (zero_val github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log)) =
            [zero_val github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log] from rfl,
          show List.drop (sint.nat (W64 1)) (List.replicate 2
            (zero_val github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log)) =
            [zero_val github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log] from rfl]
        iapply BigSepL.bigSepL_cons.2
        isplitl [Hc0]
        · rw [show W64 ((0 : Nat) : Int) = W64 0 from rfl, show W64 (((0 : Nat) : Int) + 1) = W64 1 from rfl]
          iexact Hc0
        iapply BigSepL.bigSepL_cons.2
        isplitl [Hc1]
        · rw [show W64 ((1 : Nat) : Int) = W64 1 from rfl, show W64 (((1 : Nat) : Int) + 1) = W64 2 from rfl]
          iexact Hc1
        iapply BigSepL.bigSepL_nil.2; iempintro
      ipersist ls
      -- the wait group
      imod sync.init_WaitGroup (sync.join.wgjN.@"wg") wg_ptr $$ wg with ⟨%γwg, #Hwg, Hctr, Hwaiters⟩
      imod sync.join.init _ γwg $$ [Hctr Hwaiters] with Hadd
      · iframe #; iframe
      ihave Hadd := sync.join.ownAdder_wand
        iprop([∗list] j ∈ List.range (sint.nat (W64 0)), cellRes (GF := GF) ls j) wg_ptr (W32 0) iprop(True) $$ [] Hadd
      · iintro _
        rw [show sint.nat (W64 0) = 0 from rfl, List.range_zero]
        iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
        iempintro
      ihave IL : (∃ (k : w64) (n : w32),
          "i" ∷ i_ptr ↦ k ∗ "Hlt" ∷ levelTok 0 ∗
          "Hadd" ∷ sync.join.ownAdder wg_ptr n ([∗list] j ∈ List.range (sint.nat k), cellRes (GF := GF) ls j) ∗
          "Hcells" ∷ ([∗list] j ∈ List.range' (sint.nat k) (2 - sint.nat k),
            slice.slice ls github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log (W64 ((j : Nat) : Int)) (W64 (((j : Nat) : Int) + 1)) ↦* [zero_val github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log]) ∗
          "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 2 ∧ sint.Z n = sint.Z k⌝ : IProp GF)
        $$ [i Hlt Hadd Hcells]
      · iexists W64 0, W32 0
        iframe
        ipureintro; decide
      wp_for IL
      have hcsZ : sint.Z cs.len = 2 := by have h1 := Hcsl.2; word
      wp_if_destruct
      · -- goroutine `k`: `wg.Add(1)`, `go func() { ls[i] = Sample(cli, NewShared(cli)); wg.Done() }()`
        have hlt2 : sint.Z k < 2 := by rw [← hcsZ]; exact Hif
        have hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z cs.len := ⟨Hk.1, Hif⟩
        have hkk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
        obtain ⟨cl, hcl⟩ : ∃ cl, clL[sint.nat k]? = some cl :=
          ⟨_, List.getElem?_eq_getElem (by rw [hcl2]; word)⟩
        simp only [hb, _root_.and_self, ↓reduceIte]
        wp_apply (wp_load_slice_index cs (sint.Z k) clL DFrac.discard cl Hk.1) $$ [] as -
        · iframe #; ipureintro; exact hcl
        ihave #Hc1 := (BigSepL.bigSepL_lookup (Φ := fun _ cl =>
          iprop(k8sClient (distEtcd epsL (Classical.choice hV) Γ) cl ∗
            clientKvOk cl Γ.kv ∗ clientKvOkNR cl Γ.kv ∗ clientWatchOk cl Γ.kv)) hcl) $$ Hcl
        icases Hc1 with ⟨#Hk8, #Hok, #Hnr, #Hwo⟩
        (try wp_auto)
        wp_apply (sync.join.WaitGroup.wp_Add (cellRes (GF := GF) ls (sint.nat k)) wg_ptr _ n) $$ [Hadd]
          as ⟨Hadd, Hdone⟩
        · iframe #; iframe
          ipureintro; have := Hk.2.2; word
        rw [show 2 - sint.nat k = (2 - (sint.nat k + 1)) + 1 by word, List.range'_succ]
        icases BigSepL.bigSepL_cons.1 $$ Hcells with ⟨Hcell, Hcells⟩
        have h1c : 1 ≤ sint.Z c := by rw [hc4]; unfold compactorMachines; decide
        ihave #Hsh := Hcs $$ %h1c
        icases Hsh with ⟨%γ, #Hsh⟩
        ihave #Heps2 := Hep $$ %hc4
        ihave #Pcmp : isPkgInit (PROP := IProp GF)
            pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.compactor $$ []
        · iPkgInit
        ipersist cli
        ipersist i
        (try wp_auto)
        wp_apply wp_fork_level0 $$ [Hdone Hcell]
        · iintro Hlt0
          (try wp_auto)
          wp_apply (wp_NewShared cl (distEtcd epsL (Classical.choice hV) Γ) Γ.kv γ
            (distEtcd_kvSame _ _ _) hcmp hcret) $$ [Hlt0] as %c' ⟨Hlt0, %cl', %γc, Hic, Hlb⟩
          · iframe #; iframe
            rw [show (distEtcd epsL (Classical.choice hV) Γ).eps = epsL from rfl]; iexact Heps2
          (try wp_auto)
          wp_apply (wp_Sample cl γr Γ.kv Γ.kv γ c' cl' γc (kvSame_refl _)) $$ [Hlt0 Hic Hlb]
            as %v ⟨Hlt0, %m, Hv, %Hm⟩
          · iframe #; iframe
          (try wp_auto)
          have hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z ls.len := ⟨Hk.1, by rw [hls2]; exact hlt2⟩
          simp only [hb', _root_.and_self, ↓reduceIte]
          have hWk : W64 ((sint.nat k : Nat) : Int) = k := by word
          rw [hWk, ← sliceIndexRef_slice0 ls k (W64 (((sint.nat k : Nat) : Int) + 1))]
          wp_apply (wp_store_slice_index (V := github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log)
            (slice.slice ls github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log k
              (W64 (((sint.nat k : Nat) : Int) + 1))) 0
            [zero_val github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log] v) $$ [Hcell] as Hcell
          · iframe; ipureintro; simp
          imod ownSlice_persist _ _ _ $$ Hcell with #Hcell
          (try wp_auto)
          wp_apply (sync.join.WaitGroup.wp_Done (cellRes (GF := GF) ls (sint.nat k)) wg_ptr)
            $$ [Hdone Hcell Hv]
          · iframe #; iframe Hdone
            unfold cellRes
            iexists v, m
            rw [hWk]
            iframe
            isplitl []
            · iExactEq Hcell; rfl
            ipureintro; exact Hm
          (try wp_auto)
          iframe Hlt0
        (try wp_auto)
        wp_for_post
        have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
        iframe
        iexists (k + W64 1), (n + W32 1)
        rw [hk1]
        iframe
        isplitl [Hadd]
        · iapply sync.join.ownAdder_wand $$ [] Hadd
          iintro ⟨H1, H2⟩
          rw [List.range_succ]
          iapply BigSepL.bigSepL_snoc.2
          iframe
        ipureintro
        have := Hk.2.2
        refine ⟨by word, by word, by word⟩
      -- the loop's end: both goroutines started; `Wait`, then the two cells back into `ls`
      have hkn : sint.nat k = 2 := by have := Hif; have := Hk.2.1; rw [hcsZ] at *; word
      rw [hkn]
      (try wp_auto)
      wp_apply (sync.join.WaitGroup.wp_Wait _ n wg_ptr) $$ [Hadd] as ⟨Hres, -⟩
      · iframe #; iframe
      iclear Hcells
      rw [show List.range 2 = [0, 1] from rfl]
      icases BigSepL.bigSepL_cons.1 $$ Hres with ⟨H0, Hres⟩
      icases BigSepL.bigSepL_cons.1 $$ Hres with ⟨H1, -⟩
      unfold cellRes
      icases H0 with ⟨%v0, %m0, #Hc0, #Hv0, %Hm0⟩
      icases H1 with ⟨%v1, %m1, #Hc1, #Hv1, %Hm1⟩
      ihave #Hls := (ownSlice_split_all (W64 1) ls DFrac.discard [v0, v1]
        ⟨by decide, by rw [hls2]; decide⟩).2 $$ [Hc0 Hc1]
      · rw [hls2]
        isplitl [Hc0]
        · iExactEq Hc0; rfl
        · iExactEq Hc1; rfl
      iapply HΦr
      iframe Hlt
      iexists [m0, m1]
      have hall : ∀ l ∈ [m0, m1], k8s_compactor.LogOk l ∧ k8s_compactor.LogShape l := by
        intro l hl
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hl
        rcases hl with rfl | rfl
        · exact Hm0
        · exact Hm1
      isplitl
      · iunfold compWire
        iexists ls, [v0, v1]
        isplitl []
        · ipureintro; exact ⟨rfl, logsBytes_length_lt _ hall (by simp)⟩
        isplitl []
        · iexact Hls
        iapply BigSepL2.bigSepL2_cons.2
        iframe #
        iapply BigSepL2.bigSepL2_nil.2
        iempintro
      unfold compQ
      ipureintro
      exact fun l hl => (hall l hl).1
    iexact Hlt
  iexfalso; iexact Hf

end proof

end k8s_dist
end EtcdGrove
end Perennial
