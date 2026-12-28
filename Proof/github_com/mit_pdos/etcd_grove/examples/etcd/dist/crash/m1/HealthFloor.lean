/-
**A healthy answer and the member's KV floor** (Lean-first, #102 item 9): a linearizable read completed at a member whose
generation has claimed its KV floor raises the floor to the revision the client named in the request table before it
asked (`HealthProto.lean`), so the member's later answers, by this process or a restarted one, are at least that new.
* `healthFreshAt_floor`: what `etcdhttp.HandleHealth` takes, at the member's protocol `healthFr γt (some γ)`.
* `memberHealth_floor`: a started member claims its floors and serves its health endpoints (`MainLogger.wp_proofRunB`'s
  `hHealth`), whether or not it keeps a KV floor, in both auth modes.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootFloor
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HealthProto
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HealthAddr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberHealth

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver

section fresh
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

open authon

/-- The revision of a log's state is one less than the log's length. -/
theorem kvModelSt_rev (γk : KVNames) (L : List EntryModel) : (kvModelSt γk L).rev = (kvModel γk L).length - 1 :=
  kvStateOf_rev _

/-- A client's read update is about the cluster's names only. -/
theorem kvReadAu_congr {γk γk' : KVNames} (h : kvCongr γk γk') (Q : KVState → IProp GF) :
    kvReadAu γk Q = kvReadAu γk' Q := by
  obtain ⟨h1, -⟩ := h
  unfold kvReadAu kvAu etcdKV; rw [h1]

theorem healthFreshAt_floor (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (Γ : DistView) (γ γt : GName)
    (H : List EntryModel) (c : w64) (hcg : kvCongr ρ.rd.kv Γ.kv) :
    isServerReadM ρ.kv.au s E ρ.rd ∗ kvfloor.floorClaimed γ Γ.kv H E.γs.slog ∗ healthTabAt γt Γ.kv ⊢
      etcdhttp.healthFreshAt E ρ.rd c (healthFr γt (some γ)) := by
  iintro ⟨#Hrd, #Hcl, #Htab⟩
  ihave ⟨#Hrl, #Hkv, -⟩ := leaseReadFacts s E ρ $$ Hrd
  iunfold etcdhttp.healthFreshAt
  iintro !> %t Hlc
  iapply (ncfupd_fupd_l (E2 := ⊤))
  imod (healthTab_get γt Γ.kv t ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Htab $Hlc] with ⟨%n, #Hel, #He⟩
  imod (v3rpc.kvLogLb_nil (GF := GF) E.γs) with #HF
  imodintro
  iapply ncfupd_ret
  -- the entry's read update, for the check's read; what it says of the log the read is served at
  ihave ⟨%Q, #Hd, #HQ⟩ : iprop(∃ Q : List EntryModel → IProp GF, kvDep ρ.rd.kv Q ∗
      □ ∀ L : List EntryModel, Q L -∗ ⌜n ≤ (kvModel ρ.rd.kv L).length - 1⌝) $$ []
  · iunfold healthEntry at He
    icases He with (%h0 | #Hau)
    · iexists (fun _ => iprop(True))
      isplitr
      · iunfold kvDep; iright; ipureintro; rfl
      iintro !> %L -
      ipureintro; omega
    · iexists (fun L => iprop(□ ⌜n ≤ (kvModelSt ρ.rd.kv L).rev⌝))
      isplitr
      · iunfold kvDep; ileft
        iexists (fun σ => iprop(⌜n ≤ σ.rev⌝))
        isplitr
        · ipureintro; rfl
        rw [kvReadAu_congr hcg]; iexact Hau
      iintro !> %L #%h
      ipureintro; rw [← kvModelSt_rev]; exact h
  iexists Q, []
  iframe Hd HF
  iintro !> #Hok
  iunfold etcdhttp.healthReadOk at Hok
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hok with ⟨%log, #Hs, -, -, %hlog, -, %L, #HL, %hL, #HqL⟩
  ihave %hn := HQ $$ %L HqL
  iintro Hnc
  imod kvInvOn_c0 ρ.raft ρ.kv ⊤ (fun _ _ => CoPset.mem_full) $$ Hkv with %hc
  imod server.kvInv_startLog ρ.raft ρ.kv $$ Hkv with %hrl
  imod srvReqLogLb_of_rlogLb ρ.raft ⊤ (fun _ _ => CoPset.mem_full) L $$ Hrl HL with ⟨%L', #HL', %heq⟩
  have hm : kvModel Γ.kv L' = log := by
    rw [← kvModel_kvCongr hcg L', ← (kvModel_eqv ρ.raft ρ.kv L L' heq hc).1]; exact hL
  have hrl' : Γ.kv.rlog = ρ.raft.raft.log := by
    rw [← hrl]; exact hcg.2.2.2.2.2.2.1.symm
  imod kvfloor.observe γ Γ.kv H E.γs.slog L' ⊤ (fun _ _ => CoPset.mem_full) $$ [Hnc] with ⟨Hnc, #Hseen⟩
  · iframe Hcl Hnc
    rw [hm, hrl']
    iunfold srvReqLogLb at HL'
    iunfold srvApi.kvLogLb at Hs
    iframe HL' Hs
  imodintro
  iframe Hnc
  iunfold healthFr
  iintro !> !> %n' #Hel'
  ihave %hnn := ghostMapElem_agree t γt _ _ n n' $$ Hel Hel'
  subst hnn
  simp only [kvFloorSeen]
  iunfold kvfloor.seen at Hseen
  iapply monoNatLbOwn_le _ (show n + 1 ≤ (kvModel Γ.kv L').length by
    rw [hm]; rw [hL] at hn; have := hlog.2.1; omega) $$ Hseen

end fresh

section member
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt] [HasExt idIssueExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [etcdstart_sem : github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Assumptions]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [http_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]
variable [π : NetProtoGS]

/-- **Before it is ready, the started member claims its floors and serves its health endpoints**, at its health address
if it has one. `fl`: whether its address's protocol has a `503` of a serializable check. With auth off, one without
it needs a member that never stops (`stop = false`); a member that may be stopped takes one with it. -/
theorem memberHealth_floor (hAlarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG)) (au K : Bool) (s : Loc)
    (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (mid : w64) (lm : lease.Mode) (γl : GName)
    (g : Option GName) (Γ : DistView) (high : List EntryModel) (df : Option (Loc → apply.AEnv GF → IProp GF))
    (a : GoString) (hcg : kvCongr ρ.rd.kv Γ.kv) {pub wt : Bool} (fl : Bool) (hfl : au = true → fl = true) (stop : Bool)
    (hst : stop = true → fl = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      server.memberUpAt au K s ρ E₀ lg γn mid lm γl false high (df := df) (pub := pub) (wt := wt) (stop := stop) ∗
      startBoth au g Γ mid high ∗ healthAddrAt (G := hG.goose_globalGS) fl a g Γ.kv ⊢ |NC={⊤}=>
        server.memberUpAt au K s ρ E₀ lg γn mid lm γl false high (df := df) (pub := pub) (wt := wt) (stop := stop) ∗
          startClaimed au g Γ mid high E₀ ∗ □ (⌜a ≠ []⌝ → etcdhttp.healthServeAt s a) := by
  iintro ⟨#Hpkg, Hup, Hst, #Ha⟩
  iintro Hnc
  icases server.memberUpAt_healthRead au K s ρ E₀ lg γn mid lm γl false high _ df pub wt fl hfl $$ Hup
    with ⟨Hup, %E, %γw, %hE, #Hrd, #Hrv, #Hrp⟩
  have hnv : fl = false → (!stop) = true := by
    intro h; cases stop
    · rfl
    · rw [hst rfl] at h; cases h
  imod startBoth_claim au g Γ mid high E₀ $$ [$Hst $Hnc] with ⟨Hnc, Hst, %H, #Hcl⟩
  ihave Hs : iprop(|={⊤}=> □ (⌜a ≠ []⌝ → etcdhttp.healthServeAt (GF := GF) s a)) $$ []
  · by_cases h : a = []
    · imodintro; iintro !> %h'; exact absurd h h'
    cases g with
    | none =>
      simp only [healthAddrAt]
      imod healthServeAt_plain hAlarms s E { ρ with wait := γw } ρ.rd fl (!stop) hnv a h $$ [] with #Hs
      · iframe #
      imodintro; iintro !> -; iexact Hs
    | some γ =>
      simp only [healthAddrAt, claimKvLink]
      ihave ⟨%γt, #Ht, #Hp⟩ := Ha $$ %h
      ihave #Hrm : isServerReadM ({ ρ with wait := γw } : ReqNames).kv.au s E ρ.rd $$ []
      · iunfold etcdhttp.healthReadSrv at Hrd
        icases Hrd with ⟨-, #Hr, -⟩
        iexact Hr
      ihave #Hfr := healthFreshAt_floor s E { ρ with wait := γw } Γ γ γt H (W64 0) hcg $$ []
      · rw [show E.γs = E₀.γs from hE.1.1]
        iframe Hrm Hcl Ht
      imod healthServeAt_of hAlarms s E { ρ with wait := γw } ρ.rd fl (!stop) hnv a (healthFr γt (some γ)) $$ [] with #Hs
      · iframe #
      imodintro; iintro !> -; iexact Hs
  imod Hs with #Hs
  imodintro
  iframe Hnc Hup Hst Hs

end member

end Perennial.EtcdGrove.etcd_dist
