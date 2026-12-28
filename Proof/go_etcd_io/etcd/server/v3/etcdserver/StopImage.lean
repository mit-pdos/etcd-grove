/-
**The stopped backend's data, observed** (the restart plan's R2b-3d stage 3, 2026-11-04;
`notes/restart-plan.md`, "R2b-3d stage 3"; over mvcc's API since R6, 2026-11-07). Lean-first (no
Rocq counterpart).

`Cleanup`'s `backend.Close`, given the server's request of the stop's commit (`commitReq_freeze`:
the idle apply thread's state for the frozen protocol, `freezeY`), returns what the stopped batch
lock held at the data `D` its file holds (`bStopView`, at the store's write invariant `mvccW d.gx`
and the server's batch-lock invariant). Two observations of it make `D`'s image, as the merged
snapshot's window (`SnapSendBranch.mergedCreate_window`) makes the snapshot's:
* the store's part: mvcc's `mvccImage_stop.law` at the writer's state (`srvApi.stopImageG`, the
  stop's `snapImageG`), with the apply thread's whole share of the store's backend;
* the server's parts: the meta keys and the tracked buckets, read by the window's observation
  (`snapObsA`) on the stopped lock's pieces (`stop_obs`), the rest buckets by `bkRestAtM_of_obs`.
`stop_imageAt` turns the two into the image clause of the applied log (`srvDiskImage`'s).
(R6: until then, `lean`'s `stop_mergedObs` read the stopped `Key` bucket through mvcc's internals,
`txn.kvWriter_keyObs`, `apply.cmpObs`, `txn.kvWriter_noCmp`, at the writer's internal `lateWD`.)
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapSendBranch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MergedImageOn
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvStop
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.TrackedLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace srvApi
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api

section stop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- MVCC returns the same backend resource after shutdown.
The live caller pairs its fractional share with the timer observation. -/
abbrev stopWith (kv : GoInterface) (γ : MvccName) (bk : mvcc.KBReal) (Pk B : IProp GF) : Prop :=
  ∀ (D : backend.Data)
    (Φ : MvccState → IProp GF),
  isMvcc kv γ ∗ B ∗
    backend.bStopView bk.γB bk.P (mvccW bk.gx) Pk D ∗
    AU <{ ∃∃ (σ : MvccState), mvccState γ σ ∗ ⌜σ.pending = none⌝ }>
      @ ⊤ \ ↑mvccN, ∅ <{ mvccState γ σ, COMM Φ σ }> ={⊤}=∗
  B ∗ backend.bStopView bk.γB bk.P (mvccW bk.gx) Pk D ∗
    ∃ (σ : MvccState) (u : Bool), Φ σ ∗ mvccImage D σ.log σ.crev u

theorem stopImageWith (Hp : persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (B : IProp GF)
    (Nx : mvcc.Log → IProp GF) (Cp : Int → IProp GF)
    [∀ l, Persistent (Nx l)] [∀ l, Timeless (Nx l)] [∀ c, Persistent (Cp c)]
    [∀ c, Timeless (Cp c)] (kv : GoInterface) (γ : MvccName)
    (γs : KVSNames) {q : Qp} (log : mvcc.Log) (c : Int) (bk : mvcc.KBReal) (Pk : IProp GF)
    (hStop : stopWith kv γ bk Pk B)
    (D : backend.Data) :
    kvStoreInvG kv γ Nx Cp γs ∗ wStQ γs q log c ∗ B ∗
      backend.bStopView bk.γB bk.P (mvccW bk.gx) Pk D ⊢
    |={⊤}=> wStQ γs q log c ∗ B ∗
      backend.bStopView bk.γB bk.P (mvccW bk.gx) Pk D ∗ ⌜imageStOk log c⌝ ∗
      ∃ u : Bool, mvccImage D log c u := by
  haveI := kvStoreInvG_persistent Hp kv γ Nx Cp γs
  iintro ⟨#Hk, Hw, HB, Hsv⟩
  imod writer_facts Nx Cp Hp Hr kv γ γs log c $$ Hk Hw with ⟨Hw, -, -, -, %Hre⟩
  ihave HAU := au_snap Nx Cp Hp kv γ γs log c (wStQ γs q log c) $$ Hk Hw []
  · iintro H; iexact H
  ihave #Hk' := Hk
  iunfold kvStoreInvG at Hk'
  icases Hk' with ⟨#Hm, -⟩
  iunfold auSnap at HAU
  imod (hStop D (fun σ => iprop(⌜σ = stAt log c⌝ ∗ wStQ γs q log c))) $$ [HB Hsv HAU]
    with ⟨HB, Hsv, %σ, %u, ⟨%Hσ, Hw⟩, #Him⟩
  · iframe Hm HB Hsv HAU
  subst Hσ
  imodintro
  iframe Hw HB Hsv
  isplitr
  · ipureintro; exact Hre
  iexists u
  rw [show (stAt log c).log = log from rfl, show (stAt log c).crev = c from rfl]
  iexact Him

/-- **The stopped backend's image at the writer's state, generic** (`snapImageG`'s analogue for the
stop): `mvccImage_stop.law` at the update the store invariant and the writer's half `wSt γs log c`
make (`au_snap`, the half given back), with the whole share of the store's backend: the data `D`
the stopped lock held (`backend.Close`'s `bStopView`, at the store's write invariant) is the image
of `(log, c)`, a state the store reaches (`writer_facts`). -/
theorem stopImageG (Hp : persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (hStop : mvccImage_stop.law (GF := GF))
    (Nx : mvcc.Log → IProp GF) (Cp : Int → IProp GF)
    [∀ l, Persistent (Nx l)] [∀ l, Timeless (Nx l)] [∀ c, Persistent (Cp c)]
    [∀ c, Timeless (Cp c)] (kv : GoInterface) (γ : MvccName)
    (γs : KVSNames) {q : Qp} (log : mvcc.Log) (c : Int) (bk : mvcc.KBReal) (Pk : IProp GF)
    (D : backend.Data) :
    kvStoreInvG kv γ Nx Cp γs ∗ wStQ γs q log c ∗ mvccBackend γ 1 (etcdStorage bk) Pk ∗
      backend.bStopView bk.γB bk.P (mvccW bk.gx) Pk D ⊢
    |={⊤}=> wStQ γs q log c ∗ mvccBackend γ 1 (etcdStorage bk) Pk ∗
      backend.bStopView bk.γB bk.P (mvccW bk.gx) Pk D ∗ ⌜imageStOk log c⌝ ∗
      ∃ u : Bool, mvccImage D log c u := by
  exact stopImageWith Hp Hr (mvccBackend γ 1 (etcdStorage bk) Pk) Nx Cp kv γ γs log c bk Pk
    (hStop kv γ bk Pk) D

end stop

end srvApi

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- I-L. (ledger "Amendment D1 stop path") **The stop's observation law at the batch lock's data family `TMs`**: the
row at `TMs` (at `True`/`True`, as `srvStopChans`/`srvBeHooked` install it) projects to `metaTMR cl`'s, which
`stop_obs` reads of the stopped lock (`snapObsAR`: the hook keys' half, the meta keys, the claim ghost's half and the
stored pair's committed row). Default `tmStopObsLaw_default`; the saved instance (`rtMeta cl tag`) by dropping
`dsRt`, `Ir` and `Q` (`rtMeta_to_metaTMR`, agy-1's). -/
def tmStopObsLaw (cl : Cluster) (TMs : TMFam GF) : Prop :=
  ∀ (π : ApplyPhys) (γB : backend.BNames) (P : backend.BParams) (mm : MetaCI),
    TMs π γB P iprop(True) (fun _ => iprop(True)) mm ⊢ metaTMR cl π γB P iprop(True) (fun _ => iprop(True)) mm

theorem tmStopObsLaw_default (cl : Cluster) : tmStopObsLaw (GF := GF) cl (@metaTMR _ _ _ _ _ cl) := by
  intro π γB P mm
  iintro H
  iexact H

/-- I-L. (ledger "Amendment D1 stop path") `batchLockInv` along `tmStopObsLaw`. -/
theorem batchLockInv_stopObs (cl : Cluster) (TMs : TMFam GF) (hproj : tmStopObsLaw cl TMs) (γA : ApplyNames)
    (γB : backend.BNames) (P : backend.BParams) :
    batchLockInv (GF := GF) γA (TMs γA.ph γB P iprop(True) (fun _ => iprop(True))) ⊢
      batchLockInv γA (metaTMR cl γA.ph γB P) := by
  iintro H
  iunfold batchLockInv at H
  icases H with ⟨%mm, H1, H2, H3, H4, H5⟩
  iunfold batchLockInv
  iexists mm
  iframe H1 H3 H4 H5
  iapply (hproj γA.ph γB P mm) $$ H2

/-- **The stopped lock's meta keys and tracked buckets** (see the file header): with the frozen
protocol at the apply thread's state `st` (`freezeY`, the stop's commit stored `ciEff γA st.k = ai`)
and its halves of the tracked buckets at the rest model's, what `Close` returned of the stopped lock
at `D` (at any client resource `W`) holds the consistent index `ai`, some term and the rest buckets
of the applied log (`bkRestAtM`, `mergedImgM`'s). -/
theorem stop_obs (secured : Bool) (cl : Cluster) (γA : ApplyNames) (E : apply.AEnv GF) (γr : ReadNames) (ai : w64)
    (A : List EntryModel) (d : mvcc.KBReal) (f : w64 → w64) (st : ApplyState) (W : IProp GF)
    (D : backend.Data) (hcK : ciKeys d.P) (hRB : ∀ n ∈ restBuckets, d.P.RB n = true)
    (hci : ciEff γA st.k = ai) (hfb : E.lg = true → leaseTTLsGeReq (appliedTableM γr A) f ∧ leaseTTLsMt E.mt (appliedTableM γr A) f) (c : w64)
    (hmtE : E.mt = γr.kv.lt.mt)
    (qo : Option Qp := none)
    -- (ledger "Amendment D1 stop path") the stopped lock's data family and its projection law
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ cl) (hproj : tmStopObsLaw cl TMs := by exact tmStopObsLaw_default _) {qc : Qp} :
    freezeYOpt γA qo st ∗
      backend.rbOwnIn d.γB membership.clusterBkts
        (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
          (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk ∗
      srvRestPart secured E.authMode d.γB
        (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
          (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk ∗
      backend.bStopView d.γB d.P W (batchLockInv γA (TMs γA.ph d.γB d.P iprop(True) (fun _ => iprop(True)))) D ∗
      -- (claim tie step 4, A3) the apply thread's half of the backend's claim ghost
      dghostVar γA.ph.ck (DFrac.own qc) c ∗
      -- (#102 item 11 stage 2, 2026-12-22) the backend's value bit: the data's stored storage version's row
      backend.hvV d.γB true ⊢
    ⌜backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta ai ∧
      (∃ t : w64, backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = encMeta t) ∧
      bkRestAtM γr.kv.lt.mt E.authMode (if E.lg then appliedTableM γr A else []) γr.kv.c0
        γr.raft.raft.boot (γr.raft.pre ++ A) D ∧
      (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = c ∧ mvcc.svKeyOk D)⌝ ∗
    -- (keepfix (c) step 1) the stored pair a committed entry, or the index 0 (`metaTMR`'s S5 row, `snapObsAR`)
    □ (⌜ai = W64 0⌝ ∨ srvCIPair cl ai (metaTermOf D)) := by
  iintro ⟨HY, Hrc, Hrn, Hsv, Hck, #Hbit⟩
  iunfold backend.bStopView at Hsv
  icases Hsv with ⟨-, HPk, -, Hhk, Hr, -, %RD, HfkD⟩
  ihave %Hwf := backend.hvRd_wf d.γB d.P (D, RD) $$ [$Hbit $HfkD]
  ihave HPk := batchLockInv_stopObs cl TMs hproj γA d.γB d.P $$ HPk
  ihave Hnone := backend.rbPart_none (GF := GF) d.γB (∅ : GMap GoString backend.BktData)
  icases srvRestPart_agree secured E.authMode d.γB _ (backend.rbData d.P D) $$ [$Hrn $Hr] with ⟨-, Hr, %Hrest⟩
  ihave Hrn := backend.rbPart_none (GF := GF) d.γB
    (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk
  icases snapObsAR cl γA d.γB d.P hcK st (fun _ => False)
    (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
      (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A))).bk (fun _ => False) ∅
    (backend.hkData d.P D) (backend.rbData d.P D) c qo $$ [HY Hrc Hrn Hnone Hck] HPk Hhk Hr
    with ⟨%h, %t, %htk, #Hpr⟩
  · iframe HY Hrc Hrn Hnone Hck
  obtain ⟨⟨hci1, -⟩, hrbD, -, hclD⟩ := h
  rw [backend.hkData_lookup, ciKeys_hk hcK (Or.inl rfl)] at hci1
  rw [backend.hkData_lookup, ciKeys_hk hcK (Or.inr rfl)] at htk
  have hci' : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta ai := by
    rw [← hci]; simpa using hci1
  have htk' : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = encMeta t := by
    simpa using htk
  have hmt : metaTermOf D = t := metaTermOf_of_metaIs (m := (ai, t)) ⟨hci', htk'⟩
  isplitr
  · ipureintro
    exact ⟨hci', ⟨t, htk'⟩, bkRestAtM_of_obs E γr A d f D hRB
      (fun n h => h.elim (fun hc => hrbD n (Or.inl hc)) (fun hr => (Hrest n hr).symm)) hfb hmtE, by
      rw [← claimOfP_KB d D]; exact hclD, svKeyOk_of_hvWfD d (backend.hvWfRv_data Hwf)⟩
  rw [hmt, ← hci]
  iexact Hpr

/-- **At the auth setting `false`, a committed log's auth state is the start's** (no-mode N3 m5a):
the KV invariant keeps no admin entry above `c0` (`kvInv`'s `γk.au = false → noAdminAbove`), and the
committed log `A` has the requested entries of a prefix of the invariant's (`srvReqLogLb_of_rlogLb`),
so its fold's auth state is `srvAuthSt0` (`kvAuth_noAdmin`). -/
theorem kvAuth_st0_of_lb (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (hau : γk.au = false) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ A ={⊤}=∗
      ⌜kvAuth γk A = srvAuthSt0⌝ := by
  have hT : ∀ (N : Namespace), (↑N : CoPset) ⊆ ⊤ := fun _ _ _ => CoPset.mem_full
  iintro #Hinv #Hr #HA
  imod srvReqLogLb_of_rlogLb γ ⊤ (hT _) A $$ Hr HA with ⟨%L₀, #HL₀, %heqv⟩
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of (hT kvN)
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  ihave ⟨HL, %Hp⟩ := srvReqLogLb_prefix γ L L₀ $$ [HL HL₀]
  · iframe HL HL₀
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  obtain ⟨-, -, -, hc, -, -, -, -, -, hna⟩ := Hok
  have hst : kvFold γk A = kvFold γk L₀ := kvFold_eqv _ γk A L₀ heqv hc
  have h0 : noAdminAbove γk.c0 L₀ := by
    intro m hm
    exact hna hau m (Hp.subset hm)
  have e : kvAuth γk A = kvAuth γk L₀ := by unfold kvAuth; rw [hst]
  rw [e]
  exact kvAuth_noAdmin γk L₀ h0

/-- **The image clause of the stopped backend's data** (the restart plan's R2b-3d stage 5a; the
pure part of `merged_image`; R6, 2026-11-07: over `mergedImgM` and mvcc's `mvccImage`, until then
`mergedObs` and `imageAt`; no-mode N3 m5a, 2026-12-06: at `E.authMode = .on γa` with the
deployment's auth setting `false`, `merged_imageOn`'s pure part, until then with auth off, over
`isServer` and `kvApplied`): the window's image `mergedImgM` of `D` at the applied index `ai` of the
applied log `A` (`kvAppliedOn`, at the auth state `sa`), with the auth buckets at `sa` (the auth row's
lent part), at the server with the KV's start values, is `srvDiskImage`'s backend clause at the KV
names: the server's parts `imageRestAt` (the auth buckets at `srvAuthSt0`: `kvAuth_st0_of_lb`), the
state reachable and short, and mvcc's image of the KV model's history at its compaction revision. -/
theorem stop_imageAt (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (γa : auth.AuthNames) (ai : w64)
    (A : List EntryModel) (x : apply.ApplyKV) (sa : auth.AuthState) (D : backend.Data)
    (hM : E.authMode = .on γa) (hau : γr.kv.au = false)
    (h0 : γr.kv.c0 = W64 0 ∧ γr.kv.log0 = [[], []])
    -- (ledger "Amendment D1 stop path") the server's families (`isServerM`'s; only its atomics are read)
    (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)] :
    mergedImgM E.authMode E.lg γr ai A x.log x.crev D ∗ ⌜authBucketsAt sa D⌝ ∗
      isServerM s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) ∗ kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ⊢
      |={⊤}=> kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) ∗
        ⌜imageRestAt γr.kv γr.raft.raft.boot ai (γr.raft.pre ++ A) D ∧
          imageStOk (kvModel γr.kv A) (crevOf γr.kv A)⌝ ∗
        (∃ u : Bool, mvcc.api.mvccImage D (kvModel γr.kv A) (crevOf γr.kv A) u) ∗
        -- (keepfix (c) step 1) the stored pair's row (`mergedImgM`'s)
        □ (⌜ai = W64 0⌝ ∨ srvCIPair γr.raft.raft.cl ai (metaTermOf D)) := by
  iintro ⟨#Hmi, %hab, #Hsrv, Hka⟩
  iunfold mergedImgM at Hmi
  icases Hmi with ⟨%hobs, ⟨%u, #Him⟩, #Hrow⟩
  obtain ⟨hci, hterm, hrest, hre⟩ := hobs
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨-, -, -, -, Hat, -, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, Hki⟩
  ihave %Hrw := srvKVInvsM_rows true s E γr $$ Hki
  ihave #Hinvs := srvKVInvsM_true s E γr $$ Hki
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#HkI, -, #HrI, -⟩
  ihave %hraft := srvRaftLogInv_fresh γr.raft $$ HrI
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨Hal, %Hch'⟩
  iunfold kvAppliedLOn at Hal
  icases Hal with ⟨#HA, Hhi, Hc, %Hl⟩
  imod kv_log_plainOn γr.raft γr.kv A $$ HkI HrI HA with %Hpl
  imod kvAuth_st0_of_lb γr.raft γr.kv A hau $$ HkI HrI HA with %hst0
  have hlm : γr.kv.lm = E.lm := (Hrw rfl).1
  imodintro
  isplitl [Hhi Hc]
  · iunfold kvAppliedOn
    isplitl [Hhi Hc]
    · iunfold kvAppliedLOn
      iframe HA Hhi Hc
      ipureintro; exact Hl
    ipureintro; exact Hch'
  have hxl : x.log = kvModel γr.kv A := by unfold kvModel; rw [← Hl]
  have hsa : sa = kvAuth γr.kv A := by unfold kvAuth; rw [← Hl]
  have hpre : γr.raft.pre = [] := by rw [hraft]
  rw [hM] at hrest
  have hT : (if E.lg then appliedTableM γr A else []) =
      kvLeases γr.kv (γr.raft.pre ++ A) := by
    cases hlg : E.lg
    · have hl0 : γr.kv.lm = .none := hlm.trans (apply.AEnv.lm_of_lg_false hlg)
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hpre, List.nil_append, kvLeasesOn_none _ A (hl0 ▸ Hpl)]
    · simp only [↓reduceIte, auth.AuthMode.isOn, appliedTableM_true]
  rw [hT] at hrest
  obtain ⟨f, hf, hb⟩ := hrest
  isplitr
  · ipureintro
    refine ⟨⟨hci, hterm, ⟨f, ?_, fun n hn hna => ?_⟩, ?_⟩, ?_⟩
    · simpa [hpre] using hf
    · have h := hb n hn (by
        by_cases hc : membership.clusterBkts n
        · exact Or.inl hc
        · exact Or.inr ⟨hc, hna⟩)
      simpa [hpre] using h
    · rw [← hst0, ← hsa]; exact hab
    · rw [← hxl, ← Hch'.2]; exact hre.1
  isplitr
  · iexists u
    rw [← hxl, ← Hch'.2]
    iexact Him
  iexact Hrow

end proof

end EtcdGrove
end Perennial
