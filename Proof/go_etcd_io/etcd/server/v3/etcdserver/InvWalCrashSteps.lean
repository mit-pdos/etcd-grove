/- Lean-first (no Rocq counterpart).

# The crash-aware durability invariant's steps, proved (etcd-dist D6, task T2 / P5, 2026-11-25)

Proofs of `InvWalCrash.lean`'s step laws (the crash's is `InvWalCrashLaws.lean`'s): the loop's `Save`
(`rnDurK_save_law_holds`), the received snapshot's `SaveSnap` (`rnDurK_saveSnap_law_holds`), the
*enter* (`rnDurK_enter_law_holds`), the apply thread's own `SaveSnap` (`rnDurK_ownSnap_law_holds`), the
stop's take (`rnDurK_take_law_holds`) and the allocation (`rnDurK_alloc_law_holds`), over the pure
steps of `InvWalCrashPure.lean`. Each opens the invariant at the WAL's client mask, strips the later
of the timeless rows, and keeps raft's side (`raftState`, the pending batch's *enter*) under it.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashPure
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]


open Perennial.EtcdGrove.Robust (walNz walWrites walRead_walNz walRead_nil_fresh)
open etcd_dist.Skel.WalG2Prefix
theorem view_blank {v : WalView} {σ : StorContents} {Hs : WalHist}
    (hv : ViewOk v σ) (hr : HistReadsK v σ Hs) (hz : walNz Hs = []) :
    σ = walFresh := by
  have h := (histReadsK_read hr hv).1
  rw [← walRead_walNz, hz, walRead_nil_fresh] at h
  exact (Option.some.inj h).symm

theorem first_received {v : WalView} {σ : StorContents} {Hs : WalHist} {b : Nat}
    (hv : ViewOk v σ) (hr : HistReadsK v σ Hs) (hp : 0 < uint.Z v.S.term)
    (hb : walBootFirst b Hs) (m : SnapshotMetadataM) (al : Bool) :
    walBootFirst b (Hs ++ [WalOpG.snap m al]) := by
  apply walBootFirst_snoc_written hb
  intro hz
  obtain rfl := view_blank hv hr hz
  rw [← hv.1.2.2.2.1] at hp
  exact (Int.lt_irrefl 0) hp

theorem first_own {vk : WalViewK} {σ : StorContents} {Hs : WalHist} {b : Nat}
    (hv : ViewOk vk.1 σ) (hr : HistReadsK vk.1 σ Hs) (hb : walBootFirst b Hs)
    (m : SnapshotMetadataM) (al : Bool) (l : List LogEntry) (e : LogEntry)
    (hpfx : l <+: vk.1.l) (he : l[uint.nat m.Index' - 1]? = some e) :
    walBootFirst b (Hs ++ [WalOpG.snap m al]) := by
  apply walBootFirst_snoc_written hb
  intro hz
  obtain rfl := view_blank hv hr hz
  have h := Nat.le_trans hpfx.length_le hv.2.2.2.1
  change l.length ≤ 0 at h
  have hn := List.getElem?_eq_some_iff.mp he
  obtain ⟨h', -⟩ := hn
  omega

theorem first_save {v : WalView} {σ : StorContents} {Hs : WalHist} {b : Nat}
    (hv : ViewOk v σ) (hr : HistReadsK v σ Hs) (hb : walBootFirst b Hs)
    (hs : HardStateM) (es : List EntryM) (h : b ≤ uint.nat (phsNext v.hs hs).Commit') :
    walBootFirst b (Hs ++ [WalOpG.save hs es]) := by
  apply walBootFirst_snoc hb
  intro hz _
  obtain rfl := view_blank hv hr hz
  refine ⟨hs, es, rfl, ?_⟩
  unfold phsNext at h
  split at h
  · rw [← hv.2.1] at h
    change b ≤ 0 at h
    omega
  · exact h

theorem walBootOrAnchor_hist {b n n' : Nat} {H H' : WalHist} {v v' : WalViewK}
    (hf : walBootOrAnchor b H n) (h : HistOkK v H n) (h' : HistOkK v' H' n')
    (hp : H <+: H') (hup : n ≤ n')
    (hfirst : walBootFirst b H → walBootFirst b H') :
    walBootOrAnchor b H' n' :=
  hf.imp hfirst (fun hc => commitBndK_step h h' hp hup b hc)

open Iris.ProofMode in
theorem rnDurK_received (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (v : WalView) :
    ⊢ rnDurInvK γn id νk h -∗ rnWalViewK νk (v, none) -∗ notCrashed -∗ £ 1 -∗
      enteredByCluster γn.cl id ={⊤}=∗ notCrashed ∗ rnWalViewK νk (v, none) ∗ ⌜0 < uint.Z v.S.term⌝ := by
  iintro #Hinv Hvw Hnc Hlc #Hpos
  iunfold rnWalViewK at Hvw
  iunfold rnWalViewKF at Hvw
  icases Hvw with ⟨%fl, Hv, Hok⟩
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, -⟩
  iinv Hinv with Hi Hclose
  all_goals first | exact CoPset.subseteq_top | skip
  icases Hi with (Hb | ⟨>Hs', >Ha', >Hok', >Htn'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hok Hok'
  iunfold rnDurBodyK at Hb
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%vk, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%σ, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%Hs, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%n, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%fv, Hb⟩
  icases Hb with ⟨>Hv0, >Hcm, >Htn, >Hr, >Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, >%Hp, Hraft, #Hrc, #Hbc, Hslot⟩
  icombine Hv Hv0 gives %Hag
  have Hvv : (v, none) = vk := (Prod.mk.inj Hag.2).1
  have Hff : fl = fv := (Prod.mk.inj Hag.2).2
  subst Hvv Hff
  by_cases hpos : 0 < uint.Z v.S.term
  rotate_left
  · imod lc_fupd_elim_later $$ Hlc Hraft with Hraft
    icases Hraft with (⟨HrS, -⟩ | ⟨Hcr, -⟩)
    · simp only [durOf]
      ihave %ht := raftState_enteredPositive γn.cl id v.S $$ HrS Hpos
      exact absurd ht hpos
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod Hclose $$ [Hv0 Hcm Htn Hr Hhh Hraft Hslot] with -
  · inext; ileft; iunfold rnDurBodyK
    iexists (v, none), σ, Hs, n, fl
    iframe Hv0 Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hraft Hrc Hbc Hslot
    ipureintro; exact Hp
  imodintro
  iframe Hnc
  isplitl [Hv Hok]
  · iunfold rnWalViewK; iexists fl; iunfold rnWalViewKF
    iframe Hv Hok
  ipureintro; exact hpos

theorem rnPendK_none (γn : SrvRaft) (id : w64) (x : CrashNames) (v : WalView) :
    rnPendK (GF := GF) γn id x (v, none) = iprop(True) := rfl

theorem walHistCerts_snoc (cl : Cluster) (sd : w64 → IProp GF) (Hs : WalHist) (o : WalOp) :
    walHistCerts (GF := GF) cl sd Hs ∗ walOpCert cl sd o ⊢ walHistCerts cl sd (Hs ++ [o]) := by
  iintro ⟨#Hc, #Ho⟩
  iunfold walHistCerts at Hc
  iunfold walHistCerts
  iapply (BigSepL.bigSepL_snoc (Φ := fun _ (o : WalOp) => walOpCert (GF := GF) cl sd o)).2
  isplitl
  · iexact Hc
  · iexact Ho

/-- (R3-35, S1) **`walRecvSaved` across an appended record** that keeps or raises the last saved commit,
given what the record owes (`walRecvSavedOp`). -/
theorem walRecvSaved_snoc (sl : Option GName) (Hs : WalHist) (k : Nat) (o : WalOp)
    (hle : uint.nat (walLastHS Hs).Commit' ≤ uint.nat (walLastHS (Hs ++ [o])).Commit') :
    walRecvSaved (GF := GF) sl Hs k ∗ walRecvSavedOp sl Hs o ⊢ walRecvSaved sl (Hs ++ [o]) k := by
  iintro ⟨#Hr, #Ho⟩
  iunfold walRecvSaved at Hr
  iunfold walRecvSaved
  imodintro
  iintro %p %m %al %j %h
  obtain ⟨hkp, hp, hpj, hj, hlt⟩ := h
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hpl : p < Hs.length
  · have hp' : Hs[p]? = some (WalOpG.snap m al) := by
      rw [List.getElem?_append_left hpl] at hp; exact hp
    by_cases hjl : j ≤ Hs.length
    · rw [List.take_append_of_le_length hjl] at hlt
      ihave H := Hr $$ %p %m %al %j []
      · ipureintro; exact ⟨hkp, hp', hpj, hjl, hlt⟩
      iexact H
    · have hj' : j = Hs.length + 1 := by omega
      subst hj'
      rw [List.take_of_length_le (by simp)] at hlt
      ihave H := Hr $$ %p %m %al %Hs.length []
      · ipureintro
        rw [List.take_length]
        exact ⟨hkp, hp', hpl, Nat.le_refl _, by omega⟩
      iexact H
  · have hpe : p = Hs.length := by omega
    subst hpe
    have ho : o = WalOpG.snap m al := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hp
      simpa using hp
    subst ho
    have hj' : j = Hs.length + 1 := by omega
    subst hj'
    rw [List.take_of_length_le (by simp), walLastHS_snoc_snapP] at hlt
    iunfold walRecvSavedOp at Ho
    iapply Ho
    ipureintro; exact hlt

/-- (P5-RESTART, option (B)) **A record that keeps or raises the last saved commit extends the body's
certificates**, given its own (`walOpCert`) and (R3-35, S1) what it owes `walRecvSaved`. -/
theorem walHistCertsK_snoc (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (Hs : WalHist) (n : Nat) (o : WalOp)
    (hle : uint.nat (walLastHS Hs).Commit' ≤ uint.nat (walLastHS (Hs ++ [o])).Commit')
    (hod : walNoDrop [o]) :
    walHistCertsK (GF := GF) cl sl sd Hs n ∗ walOpCert cl sd o ∗ walRecvSavedOp sl Hs o ⊢
      walHistCertsK cl sl sd (Hs ++ [o]) n := by
  iintro ⟨#Hk, #Ho, #Hro⟩
  iunfold walHistCertsK at Hk
  icases Hk with ⟨%σ0, %k, %Hb, #Hc0, #Hd0, #Hc, #Hdk, #Hrs⟩
  obtain ⟨hkn, hb⟩ := Hb
  have hk : k ≤ Hs.length := hb.1
  ihave #Hc' := walHistCerts_snoc cl sd (Hs.drop k) o $$ [Hc Ho]
  · iframe Hc Ho
  ihave #Hrs' := walRecvSaved_snoc sl Hs k o hle $$ [Hrs Hro]
  · iframe Hrs Hro
  iunfold walHistCertsK
  iexists σ0, k
  rw [List.drop_append_of_le_length hk, List.take_append_of_le_length hk]
  iframe Hc0 Hd0 Hc' Hdk Hrs'
  ipureintro
  exact ⟨hkn, certBaseK_snoc o hb hle hod⟩

/-- (P5-RESTART, option (B)) The body's certificates at a higher synced lower bound. -/
theorem walHistCertsK_mono (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (Hs : WalHist) (n n' : Nat)
    (hn : n ≤ n') : walHistCertsK (GF := GF) cl sl sd Hs n ⊢ walHistCertsK cl sl sd Hs n' := by
  iintro #Hk
  iunfold walHistCertsK at Hk
  icases Hk with ⟨%σ0, %k, %Hb, #Hc0, #Hd0, #Hc, #Hdk, #Hrs⟩
  iunfold walHistCertsK
  iexists σ0, k
  iframe Hc0 Hd0 Hc Hdk Hrs
  ipureintro
  exact ⟨Nat.le_trans Hb.1 hn, Hb.2⟩

/-- (P5-RESTART, option (B)) **The body's certificates at an allocation**: from the records `σ` the whole
history reads as (`HistReads`), certified, the base at the history's end (no record after it). -/
theorem walHistCertsK_alloc (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (Hs : WalHist)
    (σ : StorContents)
    (hr : HistReads σ Hs) :
    walSnapCert (GF := GF) cl σ ∗ walSnapDur sd σ ∗ walDanglingValid cl sl Hs ⊢
      walHistCertsK cl sl sd Hs Hs.length := by
  iintro ⟨#Hc0, #Hd0, #Hdg⟩
  iunfold walHistCertsK
  iexists σ, Hs.length
  rw [List.drop_length, List.take_length]
  iframe Hc0 Hd0 Hdg
  isplitr
  · ipureintro; exact ⟨Nat.le_refl _, certBaseK_restart hr⟩
  isplitr
  · iunfold walHistCerts; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
  -- (R3-35, S1) no record at or after the history's end
  iunfold walRecvSaved
  imodintro
  iintro %p %m %al %j %h
  obtain ⟨h1, h2, -⟩ := h
  rw [List.getElem?_eq_none (by omega)] at h2
  cases h2

/-- (P5-RESTART, option (B)) **A restart's records have the snapshot of no data, or none** (their read's,
`walRead_snapSrc`): so with a trivial durability (`bootstrappedRaft.newRaftNode`'s `sd`) their snapshot is
durable. -/
theorem rnRestartWal_snapDurTriv (cl : Cluster) (sl : Option GName) (h : WalH GF) (γs : GName)
    (ab : WalHist → Nat → IProp GF) (sd : w64 → IProp GF) (σ : StorContents) (k : Nat) :
    rnRestartWal cl sl h γs ab sd σ k ⊢ rnRestartWal cl sl h γs ab sd σ k ∗ walSnapDur (fun _ => iprop(True)) σ := by
  iintro Hw
  iunfold rnRestartWal at Hw
  icases Hw with ⟨%Hs, %c, Hr, Hab, #Hsy, %Hp, #Hdg, #Hrc⟩
  have hrd : walRead Hs = some σ := Hp.2.1
  isplitl [Hr Hab]
  · iunfold rnRestartWal
    iexists Hs, c
    iframe Hr Hab Hsy Hdg Hrc
    ipureintro; exact Hp
  iunfold walSnapDur
  rcases walRead_snapSrc hrd with ⟨-, hn⟩ | ⟨m, -, -, hsn, -⟩
  · ileft; ipureintro; exact hn
  · iright; iexists m
    isplitr
    · ipureintro; exact hsn
    imodintro; itrivial

/-- (P5-RESTART) **A read's snapshot is durable at the trivial durability** (`walRead_snapSrc`: the snapshot of no
data, or none). -/
theorem walSnapDurTriv_of_read {Hs : WalHist} {σ : StorContents} (hrd : walRead Hs = some σ) :
    ⊢ walSnapDur (GF := GF) (fun _ => iprop(True)) σ := by
  iunfold walSnapDur
  rcases walRead_snapSrc hrd with ⟨-, hn⟩ | ⟨m, -, -, hsn, -⟩
  · ileft; ipureintro; exact hn
  · iright; iexists m
    isplitr
    · ipureintro; exact hsn
    imodintro; itrivial

/-- (I-W; ledger 5fcb33bfa0e, option (b)) **The solo restart's handover from the files' history** (`NewServerR`:
`wal.restartOk_startRK`'s files-level history): the history's share allocated at `Hs` (one half in the handover, the
other with the history's authority in a generic owner, `walHistInvK`) and the WAL's abstract state at `md` and the
history's writing count (the slot's half in the handover, the owner's its companion `walAbsPartK`); the reads from
the mark `|Hs|` on committed: the only one is the whole history's, `σ`, committed in `l` (`ReadCmt`, from raft's
durable state, `ReadCmt.of_holds`) with its snapshot durable at `sd`. -/
theorem rnRestartWal_allocRK (E : CoPset) (cl : Cluster) (sl : Option GName) (h : WalH GF) (md : Robust.WalMeta)
    (sd : w64 → IProp GF) (σ : StorContents) (Hs : WalHist) (l : List LogEntry)
    (hp : walIdxLe (2 ^ 61 - 1) Hs ∧ walRead Hs = some σ ∧ walCommitLe Hs ∧ walCommitMono Hs ∧
      walNoDangling Hs ∧ SnapPos Hs)
    (hc : ReadCmt σ l) :
    ⊢ walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc Hs.length) -∗ walDanglingValid cl sl Hs -∗
      isCommittedLogLb cl l -∗ walSnapDur sd σ ={E}=∗
      ∃ γs γw : GName, rnRestartWal cl sl h γs (walAbsPartK γw md) sd σ Hs.length ∗
        walHistAccK h γs (walAbsPartK γw md) cl sd Hs.length := by
  iintro Hr #Hsy #Hdg #Hl #Hd
  imod (mono_list_own_alloc (GF := GF) Hs) with ⟨%γs, Hsh, -⟩
  ihave Hsh : walHistShK γs 1 Hs $$ [Hsh]
  · iunfold walHistShK; iexact Hsh
  icases (walHistShK_split_half (GF := GF) γs Hs).1 $$ Hsh with ⟨Hsh1, Hsh2⟩
  imod (ghostVar_alloc (GF := GF) (Robust.WalAbs.made md (Robust.walReadsOf Hs) (Robust.walNz Hs).length))
    with ⟨%γw, Hg⟩
  icases (ghostVar_split_half γw 1 _).1 $$ Hg with ⟨Hg1, Hg2⟩
  imod (walHistInvK_alloc E h γs (walAbsPartK γw md) Hs (Robust.walNz Hs).length) $$ Hr Hsh2 [Hg2] with #Hown
  · iunfold walAbsPartK; iframe Hg2; ipureintro; exact Nat.le_refl _
  ihave #Hacc := walHistInvK_acc h γs (walAbsPartK γw md) cl sd Hs.length (walAbPairOk_part γw md)
    (hT := fun _ _ => inferInstance) $$ Hown
  imodintro
  iexists γs, γw
  iframe Hacc
  iunfold rnRestartWal
  iexists Hs, (Robust.walNz Hs).length
  iframe Hsh1 Hsy Hdg
  isplitl [Hg1]
  · iunfold walAbsPartK; iframe Hg1; ipureintro; exact Nat.le_refl _
  isplitr
  · ipureintro; exact hp
  iunfold walReadsCommitted
  isplitr
  · ipureintro; exact Nat.le_refl _
  imodintro
  iintro %j %σ' %hj
  obtain ⟨h1, h2, hr⟩ := hj
  have hjl : j = Hs.length := by omega
  subst hjl
  rw [List.take_length, hp.2.1, Option.some.injEq] at hr
  subst hr
  iunfold walReadOk
  iframe Hd
  iexists l; iframe Hl; ipureintro; exact hc

/-- (C10) **The history's last read's snapshot record is certified** (`walHistCertsK_snapCert` at the whole history),
for the slot's `walReadOk` of a new read. -/
theorem walHistCertsK_readsDur (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (Hs : WalHist) (n : Nat)
    (hn : n ≤ Hs.length) :
    walHistCertsK (GF := GF) cl sl sd Hs n ⊢ □ ∀ σ, ⌜walRead Hs = some σ⌝ -∗ walSnapDur sd σ := by
  iintro #Hk
  imodintro
  iintro %σ %hr
  ihave ⟨-, #Hd⟩ := walHistCertsK_snapCert cl sl sd Hs n Hs.length σ hn (Nat.le_refl _)
    (by rw [List.take_length]; exact hr) $$ Hk
  iexact Hd

/-- **The loop's `Save`** (`rnDurK_save.law`). -/
theorem rnDurK_save_law_holds : rnDurK_save.law (GF := GF) := by
  intro γn id νk h v v' hs es γb nd st st' ms q Hst Hda Hidx Hcl Hcmono HsaveFloor
  obtain ⟨Hpn, Hpfx, Hstep⟩ := Hst
  iintro #Hinv Hvw #Hl' #Hdc #Hsp Hrec Hsy0 #Hbc0
  ihave #Hsy1 : ⌜v.pend = none⌝ ∨ walSyncedNzK νk.γs h $$ [Hsy0]
  · cases hp : v.pend with
    | none => ileft; ipureintro; rfl
    | some m => iright; iapply Hsy0 $$ %m %rfl
  try iclear Hsy0
  iunfold rnWalViewK at Hvw
  iunfold rnWalViewKF at Hvw
  icases Hvw with ⟨%fl, Hv, Hok⟩
  iauintro
  unfold atomic_acc
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, -⟩
  iinv Hinv with Hi Hclose
  all_goals first | exact fun _ h => h | skip
  icases Hi with (Hb | ⟨>Hs', >Ha', >Hok', >Htn'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hok Hok'
  iunfold rnDurBodyK at Hb
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%vk, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%σ, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%Hs, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%n, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%fv, Hb⟩
  icases Hb with ⟨>Hv0, >Hcm, >Htn, >Hr, >Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, >%Hp, Hraft, #Hrc, #Hbc, Hslot⟩
  icases Hslot with ⟨>Hslot, Hcmt⟩
  icombine Hv Hv0 gives %Hag
  have Hvv : (v, none) = vk := (Prod.mk.inj Hag.2).1
  have Hff : fl = fv := (Prod.mk.inj Hag.2).2
  subst Hvv Hff
  obtain ⟨Hview, -, Hho, Hrk, Hfloor⟩ := Hp
  obtain ⟨Hsok, -, Hview'⟩ := Hstep σ Hview
  ihave Hlend := walSlotK_lend γn.cl νk Hs n $$ Hslot
  icases Hlend with ⟨%c, Hab, Hback⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  have hlast : walLastHS Hs = v.hs := by rw [histReadsK_hs Hrk, Hview.2.1]
  iexists Hs, c
  iframe Hr Hab
  isplit
  · iintro ⟨Hr, Hab⟩
    imod Hmask with -
    ihave Hslot := Hback $$ %Hs %n %(⟨List.prefix_refl _, Nat.le_refl _, Hho.1.1, fun hh => hh⟩) Hab
    imod Hclose $$ [Hv0 Hcm Htn Hr Hhh Hraft Hslot Hcmt] with -
    · inext; ileft; iunfold rnDurBodyK
      iexists (v, none), σ, Hs, n, fl
      iframe Hv0 Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hraft Hrc Hbc Hslot Hcmt
      ipureintro; exact ⟨Hview, fun _ _ _ hp => by simp at hp, Hho, Hrk, Hfloor⟩
    imodintro
    iframe Hv Hok Hrec
  · iintro ⟨Hr, Hab⟩
    imod Hmask with -
    let vk' : WalViewK := (v', some (v, γb, Hs.length))
    imod (ghostVar_update_halves ((vk', false) : WalViewK × Bool) νk.ν.view _ _) $$ Hv Hv0 with ⟨Hv, Hv0⟩
    have hr' : recsOf v' (walSave (recsOf v σ) hs es) = walSave (recsOf v σ) hs es := by
      unfold recsOf; rw [Hpn]
    have Hh' := Hview'.1
    have hb' : (walSave (recsOf v σ) hs es).b ≤ (walSave (recsOf v σ) hs es).commit := Hh'.2.2.2.2.2.1
    have hcl' := storageHolds_commit_le_last Hh' Hcl
    have Hrk' := histReads_save Hrk Hview Hpn Hsok Hview' hcl' (by rw [hlast]; exact Hcmono)
    obtain ⟨hrd', hcle'⟩ := histReadsK_read Hrk' Hview'
    -- (W02 the mark) the synced mark raised over a pending snapshot's synced prefix that writes (within the history)
    ihave ⟨Hr, %n', %hsel, #Hsy'⟩ : walHistShK νk.γs (1 : Qp).half (Hs ++ [WalOpG.save hs es]) ∗
        ∃ n' : Nat, ⌜n ≤ n' ∧ n' ≤ Hs.length + 1 ∧
          (Robust.walNz ((Hs ++ [WalOpG.save hs es]).take n') = [] → v.pend = none)⌝ ∗
        ▷ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n') $$ [Hr]
    · have hnl := Hho.1.1
      icases Hsy1 with (%hpn0 | #H1)
      · iframe Hr; iexists n; iframe Hsy; ipureintro
        exact ⟨Nat.le_refl _, by omega, fun _ => hpn0⟩
      · iunfold walSyncedNzK at H1
        icases H1 with ⟨%Hp, #HpLb, #HpSy, %hpnz⟩
        ihave %hpre := walHistShK_lb_agree νk.γs _ _ Hp $$ Hr HpLb
        iframe Hr
        iexists max n Hp.length
        isplitr
        · ipureintro
          have := hpre.length_le
          simp only [List.length_append, List.length_singleton] at this
          refine ⟨Nat.le_max_left _ _, by omega, fun hz => absurd hz ?_⟩
          exact walNz_take_ne_of_prefix hpre (Nat.le_max_right _ _) hpnz
        · rcases Nat.le_total n Hp.length with hle | hle
          · rw [Nat.max_eq_right hle]; inext; iexact HpSy
          · rw [Nat.max_eq_left hle]; iexact Hsy
    obtain ⟨hnn, hn', hpn⟩ := hsel
    have Hho' : HistOkK vk' (Hs ++ [WalOpG.save hs es]) n' :=
      histOk_save Hho hnn hn' hpn hrd' hcle' Hh' Hidx (by rw [hlast]; exact Hcmono)
    icases walHistShK_lb νk.γs _ (Hs ++ [WalOpG.save hs es]) $$ Hr with ⟨Hr, #HsLb⟩
    ihave #Hidx' : monoListIdxOwn νk.γs Hs.length (WalOpG.save hs es) $$ []
    · iunfold walHistShLbK at HsLb
      iapply (monoListIdxOwn_get (l := Hs ++ [WalOpG.save hs es]) Hs.length (WalOpG.save hs es)
        (by rw [List.getElem?_append_right (Nat.le_refl _)]; simp)); iexact HsLb
    ihave Hcmt := walCommitK_mono νk Hs (Hs ++ [WalOpG.save hs es]) n n' (commitBndK_step Hho Hho' (List.prefix_append _ _) hnn) $$ Hcmt
    ihave Hslot := Hback $$ %(Hs ++ [WalOpG.save hs es]) %n' %(⟨List.prefix_append _ _, hnn, Hho.1.1, fun _ => by simp⟩) Hab
    ihave #Hhc' : ▷ walHistCertsK γn.cl (γn.snapLoc id) νk.sd (Hs ++ [WalOpG.save hs es]) n' $$ []
    · inext
      ihave #Hhc0 := walHistCertsK_snoc γn.cl (γn.snapLoc id) νk.sd Hs n (WalOpG.save hs es)
          (by rw [walLastHS_snoc_saveP, hlast]; exact Hcmono) (by intro h hm; simp at hm) $$ [Hhc]
      · iframe Hhc
        isplit
        · simp only [walOpCert]; itrivial
        · simp only [walRecvSavedOp]; itrivial
      iapply walHistCertsK_mono γn.cl (γn.snapLoc id) νk.sd _ n n' hnn $$ Hhc0
    ihave #Hrc' : ▷ walReadsCommitted γn.cl νk.sd νk.rk (Hs ++ [WalOpG.save hs es]) $$ []
    · inext
      iapply walReadsCommitted_snoc $$ Hrc
      imodintro
      iintro %σ1 %hr1
      ihave #Hd1 := (walHistCertsK_readsDur γn.cl (γn.snapLoc id) νk.sd _ n' (by simp; omega)) $$ Hhc'
      ihave #Hd2 := Hd1 $$ %σ1 %hr1
      rw [hrd'] at hr1
      cases hr1
      iunfold walReadOk
      iframe Hd2
      iunfold durCommitted at Hdc
      icases Hdc with ⟨%fp, %hfp, #Hl⟩
      iexists _; iframe Hl; ipureintro; exact ReadCmt.of_holds Hh' hfp.1 hfp.2
    imod Hclose $$ [Hv0 Hcm Htn Hr Hraft Hrec Hslot Hcmt] with -
    · inext; ileft; iunfold rnDurBodyK
      ihave #Hbr' := rnBaseRowK_save (γn.snapLoc id) v v' σ hs es Hpfx Hpn $$ Hbr
      iexists vk', walSave (recsOf v σ) hs es, Hs ++ [WalOpG.save hs es], n', false
      rw [hr', walSnapCert_save]
      rw [show entL vk' = v.l from rfl]
      iframe Hv0 Hcm Htn Hr Hsc Hsy' Hhc' Hbr' Hslot Hcmt Hrc'
      isplitr
      · ipureintro; intro h; cases h
      isplitr
      · iunfold rnLogLbsK
        iunfold rnLogLbsK at Hlb
        icases Hlb with ⟨#Hl0, -⟩
        iframe Hl' Hl0
      isplitr
      · ipureintro
        exact ⟨Hview', fun v0 γ0 pos hp => by
          simp only [vk', Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, -, -⟩ := hp; exact ⟨Hda, Hpfx⟩, Hho', Hrk', walBootOrAnchor_hist Hfloor Hho Hho' (List.prefix_append _ _) hnn (fun hb => first_save Hview Hrk hb hs es HsaveFloor)⟩
      isplitl [Hraft Hrec]
      · icases Hraft with (⟨HrS, -⟩ | Hc)
        · ileft
          simp only [vk', durOf]
          iframe HrS
          rw [rnPendK_some]
          iexists nd, st, st', ms, q
          iframe Hsp Hrec
        · iright; iexact Hc
      iunfold walBcK; iright; iexact Hbc0
    imodintro
    isplitr
    · iunfold walAppendOkK; iframe Hrc'; ipureintro; exact walAppendOkP_of_histOk Hho'
    isplitl [Hv Hok]
    · iunfold rnWalViewK; iexists false; iunfold rnWalViewKF
      iframe Hv Hok
    iframe Hidx' HsLb
    ipureintro
    exact ⟨⟨_, hrd'⟩, hlast⟩

/-- (P5) **The loop's idle view describes the records** (`rnDur_viewOk`'s, the crash-aware invariant): some
records `σ` it is within (`ViewOk`), the half given back. -/
theorem rnDurK_viewOk (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (v : WalView) :
    ⊢ rnDurInvK γn id νk h -∗ rnWalViewK νk (v, none) ={⊤}=∗
      rnWalViewK νk (v, none) ∗ ⌜∃ σ, ViewOk v σ⌝ := by
  iintro #Hinv Hvw
  iunfold rnWalViewK at Hvw
  iunfold rnWalViewKF at Hvw
  icases Hvw with ⟨%fl, Hv, Hok⟩
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, -⟩
  iinv Hinv with Hi Hclose
  icases Hi with (Hb | ⟨>Hs', >Ha', >Hok', >Htn'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hok Hok'
  iunfold rnDurBodyK at Hb
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%vk, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%σ, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%Hs, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%n, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%fv, Hb⟩
  icases Hb with ⟨>Hv0, >Hcm, >Htn, >Hr, >Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, >%Hp, Hraft, #Hrc, #Hbc, Hslot⟩
  icombine Hv Hv0 gives %Hag
  have Hvv : (v, none) = vk := (Prod.mk.inj Hag.2).1
  have Hff : fl = fv := (Prod.mk.inj Hag.2).2
  subst Hvv Hff
  imod Hclose $$ [Hv0 Hcm Htn Hr Hhh Hraft Hslot] with -
  · inext; ileft; iunfold rnDurBodyK
    iexists (v, none), σ, Hs, n, fl
    iframe Hv0 Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hraft Hrc Hbc Hslot
    ipureintro; exact Hp
  imodintro
  isplitl [Hv Hok]
  · iunfold rnWalViewK; iexists fl; iunfold rnWalViewKF
    iframe Hv Hok
  ipureintro; exact ⟨σ, Hp.1⟩

open Iris.ProofMode in
/-- (I-W; ledger 2026-12-12 "the WAL's generic owner") **The live body's half of the history's share**, and the body
back from it. -/
theorem rnDurBodyK_share (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) :
    rnDurBodyK γn id νk h ⊢ ∃ Hs : WalHist, walHistShK νk.γs (1 : Qp).half Hs ∗
      (walHistShK νk.γs (1 : Qp).half Hs -∗ rnDurBodyK γn id νk h) := by
  iintro Hb
  iunfold rnDurBodyK at Hb
  icases Hb with ⟨%vk, %σ, %Hs, %n, %f, Hv, Hcm, Htn, Hsh, Hrest⟩
  iexists Hs
  iframe Hsh
  iintro Hsh
  iunfold rnDurBodyK
  iexists vk, σ, Hs, n, f
  iframe Hv Hcm Htn Hsh
  iexact Hrest

/-- (P5; v6 §2.2 step 2, item 7; ledger 2026-12-12 "the WAL's generic owner") **A read of the records, as the WAL
contract's atomic update** (`walRelease_spec`'s, crash-aware): the history is the WAL's owner's, reached through the
durability's handle (`rnDurInvK`'s access law, its read clause), read and left unchanged; the apply thread's token,
which the stop's taken state holds, gives the owner the body's half of the share (an identity update over it). -/
theorem rnDurK_read_au (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) :
    rnDurInvK γn id νk h -∗ token νk.ν.app -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      AU <{ ∃∃ (Hs : WalHist) (s : Bool), walHistH h Hs s }> @ WalFs.walAuMask, ∅
        <{ walHistH h Hs s, COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ token νk.ν.app }> := by
  iintro #Hdur Ht Hnc
  iunfold rnDurInvK at Hdur
  icases Hdur with ⟨-, #Hinv, #Hacc⟩
  iunfold walHistAccK at Hacc
  icases Hacc with ⟨-, #Hrd, -, -⟩
  ihave HP : AU <{ ∃∃ Hs : WalHist, walHistShK νk.γs (1 : Qp).half Hs }> @ ↑rnDurKN, ∅
      <{ walHistShK νk.γs (1 : Qp).half Hs, COMM token νk.ν.app }> $$ [Ht]
  · iauintro
    unfold atomic_acc
    iinv Hinv with Hi Hclose
    all_goals first | exact fun _ h => h | skip
    icases Hi with (Hb | ⟨-, >Ha', -, -⟩)
    rotate_left
    · iexfalso; iapply token_exclusive $$ Ht Ha'
    ihave Hb : ▷ (∃ Hs : WalHist, walHistShK νk.γs (1 : Qp).half Hs ∗
        (walHistShK νk.γs (1 : Qp).half Hs -∗ rnDurBodyK γn id νk h)) $$ [Hb]
    · inext; iapply rnDurBodyK_share; iexact Hb
    imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%Hs, Hb⟩
    icases Hb with ⟨>Hsh, Hw⟩
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists Hs
    iframe Hsh
    isplit
    · iintro Hsh
      imod Hmask with -
      imod Hclose $$ [Hw Hsh] with -
      · inext; ileft; iapply Hw $$ Hsh
      imodintro
      iexact Ht
    · iintro Hsh
      imod Hmask with -
      imod Hclose $$ [Hw Hsh] with -
      · inext; ileft; iapply Hw $$ Hsh
      imodintro
      iexact Ht
  iapply Hrd $$ HP Hnc

/-- (I-W; v6 §2.2 step 2 phase 2) **A durability law's update over the share, as the WAL contract's over the
history** (`rnDurInvK`'s access law, its append clause): what the loop's `Save`/`SaveSnap` and the apply thread's
`SaveSnap` pass the WAL, which also gives the WAL's lower bound through the new record. -/
theorem rnDurK_au_hist (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (o : WalOp)
    (Q : WalHist → IProp GF) :
    rnDurInvK γn id νk h -∗
      (AU <{ ∃∃ (Hs : WalHist) (c : Nat), walHistShK νk.γs (1 : Qp).half Hs ∗ νk.ab Hs c }> @ ↑rnDurKN, ∅
        <{ walHistShK νk.γs (1 : Qp).half (Hs ++ [o]) ∗ νk.ab (Hs ++ [o]) c,
          COMM walAppendOkK γn.cl νk.sd νk.rk (Hs ++ [o]) ∗ Q Hs }>) -∗
      (notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗ AU <{ ∃∃ Hs : WalHist, walHistH h Hs true }>
        @ WalFs.walAuMask, ∅
        <{ walHistH h (Hs ++ [o]) true,
          COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walHistLb h (Hs ++ [o]) ∗ Q Hs }>) := by
  iintro #Hdur HAU
  iunfold rnDurInvK at Hdur
  icases Hdur with ⟨-, -, #Hacc⟩
  iunfold walHistAccK at Hacc
  icases Hacc with ⟨#Hap, -, -, -⟩
  iapply Hap $$ HAU

theorem srvClusterN_rnDurKN : (↑srvClusterN : CoPset) ⊆ ⊤ \ ↑rnDurKN :=
  fun x h => mask_ndot_ne' nroot "raft_commit" "rnDurK" (by decide) x (srvClusterN_sub x h)

/-- **The received snapshot's `SaveSnap`** (`rnDurK_saveSnap.law`). -/
theorem rnDurK_saveSnap_law_holds : rnDurK_saveSnap.law (GF := GF) := by
  intro γn id νk h v m al Hst Hm61 HposTerm
  obtain ⟨Hpn, Hstep⟩ := Hst
  iintro #Hinv Hvw #Hsv #Hsd #Hss #Hbc0
  iunfold rnWalViewK at Hvw
  iunfold rnWalViewKF at Hvw
  icases Hvw with ⟨%fl, Hv, Hok⟩
  iauintro
  unfold atomic_acc
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, -⟩
  iinv Hinv with Hi Hclose
  all_goals first | exact rnDurKN_sub_walAuMask | skip
  icases Hi with (Hb | ⟨>Hs', >Ha', >Hok', >Htn'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hok Hok'
  iunfold rnDurBodyK at Hb
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%vk, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%σ, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%Hs, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%n, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%fv, Hb⟩
  icases Hb with ⟨>Hv0, >Hcm, >Htn, >Hr, >Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, >%Hp, Hraft, #Hrc, #Hbc, Hslot⟩
  icombine Hv Hv0 gives %Hag
  have Hvv : (v, none) = vk := (Prod.mk.inj Hag.2).1
  have Hff : fl = fv := (Prod.mk.inj Hag.2).2
  subst Hvv Hff
  obtain ⟨Hview, -, Hho, Hrk, Hfloor⟩ := Hp
  obtain ⟨-, Hview1⟩ := Hstep σ Hview
  icases Hslot with ⟨>Hslot, Hcmt⟩
  ihave Hlend := walSlotK_lend γn.cl νk Hs n $$ Hslot
  icases Hlend with ⟨%c, Hab, Hback⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists Hs, c
  iframe Hr Hab
  isplit
  · iintro ⟨Hr, Hab⟩
    imod Hmask with -
    ihave Hslot := Hback $$ %Hs %n %(⟨List.prefix_refl _, Nat.le_refl _, Hho.1.1, fun hh => hh⟩) Hab
    imod Hclose $$ [Hv0 Hcm Htn Hr Hhh Hraft Hslot Hcmt] with -
    · inext; ileft; iunfold rnDurBodyK
      iexists (v, none), σ, Hs, n, fl
      iframe Hv0 Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hraft Hrc Hbc Hslot Hcmt
      ipureintro; exact ⟨Hview, fun _ _ _ hp => by simp at hp, Hho, Hrk, Hfloor⟩
    imodintro
    iframe Hv Hok
  · iintro ⟨Hr, Hab⟩
    have hr0 : recsOf v σ = σ := by unfold recsOf; rw [Hpn]
    rw [hr0]
    imod Hmask with -
    let v2 : WalView := { v with pend := some m }
    imod (ghostVar_update_halves ((((v2, none) : WalViewK), false) : WalViewK × Bool) νk.ν.view _ _) $$ Hv Hv0
      with ⟨Hv, Hv0⟩
    have hab : uint.nat (walLastHS Hs).Commit' < uint.nat m.Index' := by
      have h1 := Hview1.2.2.2.2.2 m rfl
      simp only [StorContents.commit] at h1
      rw [histReadsK_hs Hrk]; exact h1
    have Hho' : HistOkK (v2, none) (Hs ++ [WalOpG.snap m al]) n :=
      histOk_snapAbove Hho hab rfl rfl Hm61 Hpn rfl
    have Hrk' : HistReadsK v2 σ (Hs ++ [WalOpG.snap m al]) := histReads_snapAbove Hrk Hpn
    ihave Hcmt := walCommitK_mono νk Hs (Hs ++ [WalOpG.snap m al]) n n (commitBndK_step Hho Hho' (List.prefix_append _ _) (Nat.le_refl _)) $$ Hcmt
    ihave Hslot := Hback $$ %(Hs ++ [WalOpG.snap m al]) %n %(⟨List.prefix_append _ _, Nat.le_refl _, Hho.1.1, fun _ => by simp⟩) Hab
    ihave #Hhc' : ▷ walHistCertsK γn.cl (γn.snapLoc id) νk.sd (Hs ++ [WalOpG.snap m al]) n $$ []
    · inext
      iapply walHistCertsK_snoc γn.cl (γn.snapLoc id) νk.sd Hs n (WalOpG.snap m al)
          (by rw [walLastHS_snoc_snapP]; exact Nat.le_refl _) (by intro h hm; simp at hm)
      iframe Hhc
      isplit
      · simp only [walOpCert]; iframe Hsv Hsd
      · simp only [walRecvSavedOp]; iintro !> %_; iexact Hss
    ihave #Hrc' : ▷ walReadsCommitted γn.cl νk.sd νk.rk (Hs ++ [WalOpG.snap m al]) $$ []
    · inext
      iapply (walReadsCommitted_snoc_map γn.cl νk.sd νk.rk Hs (WalOpG.snap m al) (fun σ => σ)
        (fun σ1 hr1 => ⟨σ1, by rw [walRead_snoc_snap, if_neg (by omega)] at hr1; exact hr1, rfl⟩)
        (fun _ _ _ h => h)) $$ Hrc
      iapply (walHistCertsK_readsDur γn.cl (γn.snapLoc id) νk.sd _ n (by have := Hho.1.1; simp; omega)) $$ Hhc'
    icases walHistShK_lb νk.γs _ (Hs ++ [WalOpG.snap m al]) $$ Hr with ⟨Hr, #HsLb⟩
    imod Hclose $$ [Hv0 Hcm Htn Hr Hhh Hraft Hslot Hcmt] with -
    · inext; ileft; iunfold rnDurBodyK
      ihave #Hsc' := walSnapCert_saveSnap γn.cl σ m $$ [Hsc]
      · iframe Hsc Hsv
      ihave #Hss' : snapSavedAt (γn.snapLoc id) m.Index' $$ []
      · iunfold snapSavedAt; imodintro; iexact Hss
      ihave #Hbr' := rnBaseRowK_saveSnap (γn.snapLoc id) v σ m $$ Hbr Hss'
      iexists (v2, none), σ, Hs ++ [WalOpG.snap m al], n, false
      have hr2 : recsOf v2 σ = walSaveSnap σ m := by simp [recsOf, v2]
      simp only [hr2]
      have hl2 : rnLogLbsK (GF := GF) γn.cl (v2, none) = rnLogLbsK γn.cl (v, none) := rfl
      rw [hl2]
      rw [show entL ((v2, none) : WalViewK) = entL ((v, none) : WalViewK) from rfl]
      iframe Hv0 Hcm Htn Hr Hsc' Hsy Hhc' Hlb Hbr' Hslot Hcmt Hrc'
      isplitr
      · ipureintro; intro h; cases h
      isplitr
      · ipureintro; exact ⟨Hview1, fun _ _ _ hp => by simp at hp, Hho', Hrk', walBootOrAnchor_hist Hfloor Hho Hho' (List.prefix_append _ _) (Nat.le_refl _) (fun hb => first_received Hview Hrk HposTerm hb m al)⟩
      have hd2 : durOf ((v2, none) : WalViewK) = durOf (v, none) := rfl
      have hp2 : rnPendK (GF := GF) γn id νk.x (v2, none) = rnPendK γn id νk.x (v, none) := rfl
      rw [hd2, hp2]
      iframe Hraft
      iunfold walBcK; iright; iexact Hbc0
    imodintro
    isplitr
    · iunfold walAppendOkK; iframe Hrc'; ipureintro; exact walAppendOkP_of_histOk Hho'
    iframe HsLb
    iunfold rnWalViewK; iexists false; iunfold rnWalViewKF
    iframe Hv Hok

/-- (P5 (b)) **The apply thread's own snapshot is a WAL step, the records moving** (`walOwnSnapStep` with
the records before a pending received snapshot moved too: the reads at the commits below it see the
snapshot): `walSaveSnap σ md` describes the view, and the records it describes are the old ones with the
snapshot applied. -/
theorem walOwnSnapStepK (v : WalView) (σ : StorContents) (md : SnapshotMetadataM)
    (l : List LogEntry) (e : LogEntry) (Hpfx : l <+: v.l) (Hpos : 0 < uint.nat md.Index')
    (He : l[uint.nat md.Index' - 1]? = some e) (Ht : e.term = md.Term') (Hv : ViewOk v σ) :
    recsOf v (walSaveSnap σ md) = walSaveSnap (recsOf v σ) md ∧ ViewOk v (walSaveSnap σ md) := by
  let v0 : WalView := { v with pend := none }
  have Hv0 : ViewOk v0 σ :=
    ⟨Hv.1, Hv.2.1, Hv.2.2.1, Hv.2.2.2.1, Hv.2.2.2.2.1, fun m hm => by simp [v0] at hm⟩
  obtain ⟨-, σ', hσ', hv'⟩ := walOwnSnapStep v0 σ md l e Hpfx Hpos He Ht Hv0
  have hσ'' : σ' = walSaveSnap σ md := by simpa [recsOf, v0] using hσ'
  subst hσ''
  have hlen : l.length ≤ v.l.length := Hpfx.length_le
  have hil : uint.nat md.Index' - 1 < l.length := (List.getElem?_eq_some_iff.1 He).1
  have hmc : uint.nat md.Index' ≤ σ.commit := by have := Hv.2.2.2.1; omega
  have hc2 : (walSaveSnap σ md).commit = σ.commit := by
    simp only [StorContents.commit, walSaveSnap_hs]
  refine ⟨?_, hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2.1, hv'.2.2.2.2.1, ?_⟩
  · cases hm : v.pend with
    | none => simp only [recsOf, hm]
    | some m =>
      obtain ⟨e1, e2⟩ := walSaveSnap_own_pend (σ := σ) (md := md) (m := m) Hv.1.2.2.2.2.2.1 hmc
        (Hv.2.2.2.2.2 m hm)
      simp only [recsOf, hm]
      rw [e1, e2]
  · intro m hm
    rw [hc2]; exact Hv.2.2.2.2.2 m hm

/-- **The apply thread's own `SaveSnap`** (`rnDurK_ownSnap.law`). -/
theorem rnDurK_ownSnap_law_holds : rnDurK_ownSnap.law (GF := GF) := by
  intro γn id νk h md l e al Hpos He Ht Hm61
  iintro #Hinv Ha #Hlbc #Hsv #Hsd #Hsy1 #Hbc0
  iauintro
  unfold atomic_acc
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, -⟩
  iinv Hinv with Hi Hclose
  all_goals first | exact rnDurKN_sub_walAuMask | skip
  icases Hi with (Hb | ⟨>Hs', >Ha', >Hok', >Htn'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Ha Ha'
  iunfold rnDurBodyK at Hb
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%vk, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%σ, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%Hs, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%n, Hb⟩
  imod (later_exists_except0 (PROP := IProp GF)) $$ Hb with ⟨%fv, Hb⟩
  icases Hb with ⟨>Hv0, >Hcm, >Htn, >Hr, >Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, >%Hp, Hraft, #Hrc, #Hbc, Hslot⟩
  obtain ⟨Hview, Hpo, Hho, Hrk, Hfloor⟩ := Hp
  iunfold walCommitLb at Hlbc
  ihave ⟨Hcm, %Hpv1⟩ := walCmK_lb νk (entL vk) l $$ Hcm Hlbc
  have Hpv0 : True ∧ l <+: entL vk := ⟨trivial, Hpv1⟩
  have Hpv : True ∧ l <+: vk.1.l := ⟨trivial, Hpv0.2.trans (entL_prefix Hpo)⟩
  obtain ⟨Hσ', Hok1⟩ := walOwnSnapStepK vk.1 σ md l e Hpv.2 Hpos He Ht Hview
  icases Hslot with ⟨>Hslot, Hcmt⟩
  ihave Hlend := walSlotK_lend γn.cl νk Hs n $$ Hslot
  icases Hlend with ⟨%c, Hab, Hback⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists Hs, c
  iframe Hr Hab
  isplit
  · iintro ⟨Hr, Hab⟩
    imod Hmask with -
    ihave Hslot := Hback $$ %Hs %n %(⟨List.prefix_refl _, Nat.le_refl _, Hho.1.1, fun hh => hh⟩) Hab
    imod Hclose $$ [Hv0 Hcm Htn Hr Hhh Hraft Hslot Hcmt] with -
    · inext; ileft; iunfold rnDurBodyK
      iexists vk, σ, Hs, n, fv
      iframe Hv0 Hcm Htn Hr Hhh Hsc Hsy Hhc Hlb Hbr Hraft Hrc Hbc Hslot Hcmt
      ipureintro; exact ⟨Hview, Hpo, Hho, Hrk, Hfloor⟩
    imodintro
    iframe Ha
  · iintro ⟨Hr, Hab⟩
    imod Hmask with -
    have hil : uint.nat md.Index' - 1 < l.length := (List.getElem?_eq_some_iff.1 He).1
    have He' : vk.1.l[uint.nat md.Index' - 1]? = some e := by
      obtain ⟨t, ht⟩ := Hpv.2
      rw [← ht, List.getElem?_append_left hil]; exact He
    have hlen : l.length ≤ vk.1.l.length := Hpv.2.length_le
    have hc : uint.nat md.Index' ≤ uint.nat (walLastHS Hs).Commit' := by
      rw [histReadsK_hs Hrk]
      have := Hview.2.2.2.1
      simp only [StorContents.commit] at this
      omega
    -- (W02 the mark) the mark raised over the synced prefix that writes (within the history)
    iunfold walSyncedNzK at Hsy1
    icases Hsy1 with ⟨%Hp, #HpLb, #HpSy, %hpnz⟩
    ihave %hpre := walHistShK_lb_agree νk.γs _ _ Hp $$ Hr HpLb
    have hpl : Hp.length ≤ Hs.length + 1 := by
      have := hpre.length_le; simpa using this
    have Hho' : HistOkK vk (Hs ++ [WalOpG.snap md al]) (max n Hp.length) :=
      histOk_ownSnap Hho (Nat.le_max_left _ _) (walNz_take_ne_of_prefix hpre (Nat.le_max_right _ _) hpnz)
        (by have := Hho.1.1; omega) hc Hview.2.2.2.2.1 Hpos He' Ht Hm61
    ihave #Hsy' : ▷ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc (max n Hp.length)) $$ []
    · rcases Nat.le_total n Hp.length with hle | hle
      · rw [show max n Hp.length = Hp.length from Nat.max_eq_right hle]; inext; iexact HpSy
      · rw [show max n Hp.length = n from Nat.max_eq_left hle]; iexact Hsy
    have Hrk' : HistReadsK vk.1 (walSaveSnap σ md) (Hs ++ [WalOpG.snap md al]) :=
      histReads_ownSnap Hrk Hview hc
    -- (hF0e S3b) the fresh flag is `false`: at `true` the view is `rnViewK0`, whose handed log `[]` has no index
    ipure Hhh
    have hfv : fv = false := by
      cases fv with
      | false => rfl
      | true =>
        obtain ⟨-, hv0⟩ := Hhh rfl
        subst hv0
        have : l.length = 0 := by simpa using hlen
        omega
    subst hfv
    ihave Hcmt := walCommitK_mono νk Hs (Hs ++ [WalOpG.snap md al]) n (max n Hp.length) (commitBndK_step Hho Hho' (List.prefix_append _ _) (Nat.le_max_left _ _)) $$ Hcmt
    ihave Hslot := Hback $$ %(Hs ++ [WalOpG.snap md al]) %(max n Hp.length) %(⟨List.prefix_append _ _, Nat.le_max_left _ _, Hho.1.1, fun _ => by simp⟩) Hab
    ihave #Hhc'' : ▷ walHistCertsK γn.cl (γn.snapLoc id) νk.sd (Hs ++ [WalOpG.snap md al]) (max n Hp.length) $$ []
    · inext
      ihave #Hhc' := walHistCertsK_snoc γn.cl (γn.snapLoc id) νk.sd Hs n (WalOpG.snap md al)
          (by rw [walLastHS_snoc_snapP]; exact Nat.le_refl _) (by intro h hm; simp at hm) $$ [Hhc]
      · iframe Hhc
        isplit
        · simp only [walOpCert]; iframe Hsv Hsd
        · simp only [walRecvSavedOp]; iintro !> %hlt; exfalso; omega
      iapply walHistCertsK_mono γn.cl (γn.snapLoc id) νk.sd _ n (max n Hp.length) (Nat.le_max_left _ _) $$ Hhc'
    ihave #Hrc' : ▷ walReadsCommitted γn.cl νk.sd νk.rk (Hs ++ [WalOpG.snap md al]) $$ []
    · inext
      iapply (walReadsCommitted_snoc_map γn.cl νk.sd νk.rk Hs (WalOpG.snap md al) (walSaveSnap · md)
        (fun σ1 hr1 => by
          rw [walRead_snoc_snap, if_pos hc] at hr1
          obtain ⟨τ, hτ, e⟩ := Option.map_eq_some_iff.1 hr1
          exact ⟨τ, hτ, e.symm⟩)
        (fun τ _ hτ h => ReadCmt.saveSnap md (by
          simp only [StorContents.commit]; rw [walRead_hs hτ]; exact hc) h)) $$ Hrc
      iapply (walHistCertsK_readsDur γn.cl (γn.snapLoc id) νk.sd _ (max n Hp.length) (by have := Hho.1.1; simp; omega)) $$ Hhc''
    icases walHistShK_lb νk.γs _ (Hs ++ [WalOpG.snap md al]) $$ Hr with ⟨Hr, #Hprefix⟩
    imod Hclose $$ [Hv0 Hcm Htn Hr Hraft Hslot Hcmt] with -
    · inext; ileft; iunfold rnDurBodyK
      ihave #Hsc' := walSnapCert_saveSnap γn.cl _ md $$ [Hsc]
      · iframe Hsc Hsv
      ihave #Hbr' := rnBaseRowK_ownSnap (γn.snapLoc id) vk.1 σ md (by omega) $$ Hbr
      iexists vk, walSaveSnap σ md, Hs ++ [WalOpG.snap md al], (max n Hp.length), false
      rw [Hσ']
      iframe Hv0 Hcm Htn Hr Hsc' Hsy' Hhc'' Hlb Hbr' Hraft Hslot Hcmt Hrc'
      isplitr
      · ipureintro; intro h; cases h
      isplitr
      · ipureintro; exact ⟨Hok1, Hpo, Hho', Hrk', walBootOrAnchor_hist Hfloor Hho Hho' (List.prefix_append _ _) (Nat.le_max_left _ _) (fun hb => first_own Hview Hrk hb md al l e Hpv.2 He)⟩
      iunfold walBcK; iright; iexact Hbc0
    imodintro
    isplitr
    · iunfold walAppendOkK; iframe Hrc'; ipureintro; exact walAppendOkP_of_histOk Hho'
    iframe Ha Hprefix
    ipureintro
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (walAppendOkP_of_histOk Hho').1
    refine ⟨τ, hτ, ?_⟩
    unfold StorContents.commit
    rw [walRead_hs hτ, walLastHS_snoc_snapP]
    exact hc

/-- **The loop's *enter*** (`rnDurK_enter.law`). -/
theorem rnDurK_enter_law_holds : rnDurK_enter.law (GF := GF) := by
  intro γn id νk h v v' γb pos nd st st' ms q
  letI := srvStor (GF := GF) γn
  iintro #Hinv Hnc Hlc1 Hlc2 Hvw #Hsp Hsync
  iunfold rnWalViewK at Hvw
  iunfold rnWalViewKF at Hvw
  icases Hvw with ⟨%fl, Hv, Hok⟩
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, -⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc1 Hi with Hi
  icases Hi with (Hb | ⟨Hs', Ha', Hok', Htn'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hok Hok'
  iunfold rnDurBodyK at Hb
  icases Hb with ⟨%vk, %σ, %Hs, %n, %fv, Hv0, Hcm, Htn, Hr, Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, %Hp, Hraft, #Hrc, #Hbc, Hslot⟩
  icombine Hv Hv0 gives %Hag
  have Hvv : (v', some (v, γb, pos)) = vk := (Prod.mk.inj Hag.2).1
  have Hff : fl = fv := (Prod.mk.inj Hag.2).2
  subst Hvv Hff
  obtain ⟨Hview, Hpo, Hho, Hrk, Hfloor⟩ := Hp
  have Hpfx : v.l <+: v'.l := (Hpo v γb pos rfl).2
  have hlast : walLastHS Hs = v'.hs := by rw [histReadsK_hs Hrk, Hview.2.1]
  -- (hF0e S3b) the fresh flag is `false` while a batch is pending, so its row holds at the entered view too
  ipure Hhh
  have Hhh' : fl = true → Hs = [] ∧ ((v', none) : WalViewK) = (walView0, none) := fun hf => by
    have := (Hhh hf).2; simp at this
  icases Hraft with (⟨HrS, Hpend⟩ | ⟨Hcr, -⟩)
  try dsimp only [durOf]
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  rw [rnPendK_some]
  icases Hpend with ⟨%n0, %st0, %st0', %ms0, %q0, #Hsp0, Hrec0⟩
  ihave #Heq := saved_prop_agree γb DFrac.discard DFrac.discard _ _ $$ Hsp0 Hsp
  ihave Hrec : ▷ rnPendRec γn id νk.x v.S v'.S nd st st' ms q $$ [Hrec0]
  · inext
    ihave Hiff := internalEq_iff _ _ $$ Heq
    icases Hiff with ⟨Hiff, -⟩
    iapply Hiff $$ Hrec0
  imod lc_fupd_elim_later $$ Hlc2 Hrec with Hrec
  iunfold rnPendRec at Hrec
  icases Hrec with ⟨-, Hent, Hrun, %Hst⟩
  obtain ⟨Hst1, Hst2⟩ := Hst
  ihave HrS : raftState γn.cl id st.durable $$ [HrS]
  · rw [Hst1]; iexact HrS
  iunfold readyEnter at Hent
  icases Hent with ⟨Hent, -⟩
  iunfold readyEnterLive at Hent
  imod Hent $$ %(⊤ \ ↑rnDurKN) %q %srvClusterN_rnDurKN Hnc [HrS Hrun]
    with ⟨Hnc, HrS, Hrun, Hdrv, Hmsgs⟩
  · iframe HrS Hrun
  ihave HrS : raftState γn.cl id v'.S $$ [HrS]
  · rw [← Hst2]; iexact HrS
  imod (ghostVar_update_halves ((((v', none) : WalViewK), fl) : WalViewK × Bool) νk.ν.view _ _) $$ Hv Hv0 with ⟨Hv, Hv0⟩
  -- (WAL lead 59) the handed log's authority moves to the entered log here, not at the `Save`
  ihave ⟨Hcm, Hnc⟩ := walCmK_live νk _ $$ Hcm Hnc
  imod (monoListAuthOwn_update (GF := GF) (γ := νk.ν.cm) (l := entL (v', some (v, γb, pos))) v'.l Hpfx) $$ Hcm with ⟨Hcm, #Hcl'⟩
  ihave Hcm : walCmK νk (entL ((v', none) : WalViewK)) $$ [Hcm]
  · rw [show entL ((v', none) : WalViewK) = v'.l from rfl]; iunfold walCmK; ileft; iexact Hcm
  icases Hsync with (⟨#Hsy', #Hnz⟩ | ⟨⟨%hs0, #Hop⟩, %Himp⟩)
  · -- (W02 the mark) the mark raised past the batch's record and over the synced prefix that writes
    ihave #Hnz0 := Hnz
    iunfold walSyncedNzK at Hnz0
    icases Hnz0 with ⟨%Hp, #HpLb, #HpSy, %hpnz⟩
    ihave %hpre := walHistShK_lb_agree νk.γs _ _ Hp $$ Hr HpLb
    have hposl : pos < Hs.length := Hho.1.2.1 v γb pos rfl
    have hpl : Hp.length ≤ Hs.length := hpre.length_le
    have hnl : n ≤ Hs.length := Hho.1.1
    have Hho' : HistOkK (v', none) Hs (max (max n (pos + 1)) Hp.length) :=
      histOk_enter Hho hlast (Or.inl ⟨Nat.le_max_left _ _, by omega,
        walNz_take_ne_of_prefix hpre (Nat.le_max_right _ _) hpnz⟩)
    ihave #Hhc' := walHistCertsK_mono γn.cl (γn.snapLoc id) νk.sd Hs n (max (max n (pos + 1)) Hp.length) (by omega) $$ Hhc
    icases Hslot with ⟨Hslot, Hcmt⟩
    ihave Hcmt := walCommitK_mono νk Hs Hs n (max (max n (pos + 1)) Hp.length) (commitBndK_step Hho Hho' (List.prefix_refl _) (by omega)) $$ Hcmt
    ihave Hslot := walSlotK_raise γn.cl νk Hs n (max (max n (pos + 1)) Hp.length) (by omega) Hho.1.1 $$ Hslot
    imod Hclose $$ [Hv0 Hcm Htn Hr HrS Hslot Hcmt] with -
    · inext; ileft; iunfold rnDurBodyK
      iexists (v', none), σ, Hs, max (max n (pos + 1)) Hp.length, fl
      iframe Hv0 Hcm Htn Hr Hsc Hhc' Hbr Hslot Hcmt Hrc Hbc
      isplitr
      · ipureintro; exact Hhh'
      isplitr
      · rcases Nat.le_total (max n (pos + 1)) Hp.length with hle' | hle'
        · rw [Nat.max_eq_right hle']; iexact HpSy
        rw [Nat.max_eq_left hle']
        rcases Nat.le_total n (pos + 1) with hle | hle
        · rw [Nat.max_eq_right hle]; iexact Hsy'
        · rw [Nat.max_eq_left hle]; iexact Hsy
      isplitr
      · iunfold rnLogLbsK; iunfold rnLogLbsK at Hlb
        icases Hlb with ⟨#Hl, -⟩
        iframe Hl
      isplitr
      · ipureintro; exact ⟨Hview, fun _ _ _ hp => by simp at hp, Hho', Hrk, walBootOrAnchor_hist Hfloor Hho Hho' (List.prefix_refl _) (by first | exact Nat.le_refl _ | omega) (fun h => h)⟩
      ileft; simp only [durOf]; iframe HrS
      rw [rnPendK_none]; itrivial
    imodintro
    iframe Hnc Hdrv Hmsgs Hrun
    isplitl [Hv Hok]
    · iunfold rnWalViewK; iexists fl; iunfold rnWalViewKF
      iframe Hv Hok
    isplitr
    · iright; iexact Hnz
    iunfold walCommitLb; iexact Hcl'
  · ihave %hop := walHistShK_idx_lookup νk.γs _ Hs pos (WalOpG.save hs0 [] : WalOp) $$ Hr Hop
    have Hho' : HistOkK (v', none) Hs n := histOk_enter Hho hlast (Or.inr ⟨rfl, ⟨hs0, hop⟩, Himp⟩)
    icases walHistShK_lb νk.γs _ Hs $$ Hr with ⟨Hr, #HsLb⟩
    imod Hclose $$ [Hv0 Hcm Htn Hr HrS Hslot] with -
    · inext; ileft; iunfold rnDurBodyK
      iexists (v', none), σ, Hs, n, fl
      iframe Hv0 Hcm Htn Hr Hsc Hhc Hsy Hbr Hslot Hrc Hbc
      isplitr
      · ipureintro; exact Hhh'
      isplitr
      · iunfold rnLogLbsK; iunfold rnLogLbsK at Hlb
        icases Hlb with ⟨#Hl, -⟩
        iframe Hl
      isplitr
      · ipureintro; exact ⟨Hview, fun _ _ _ hp => by simp at hp, Hho', Hrk, walBootOrAnchor_hist Hfloor Hho Hho' (List.prefix_refl _) (by first | exact Nat.le_refl _ | omega) (fun h => h)⟩
      ileft; simp only [durOf]; iframe HrS
      rw [rnPendK_none]; itrivial
    imodintro
    iframe Hnc Hdrv Hmsgs Hrun
    isplitl [Hv Hok]
    · iunfold rnWalViewK; iexists fl; iunfold rnWalViewKF
      iframe Hv Hok
    isplitr
    · -- (W02 the mark) a blank synced prefix leaves the handed log empty; else it is a synced prefix that writes
      by_cases hz : Robust.walNz (Hs.take n) = []
      · ileft; ipureintro; exact histOk_idle_nil_blank Hho' hz Hview Hrk
      · iright
        iunfold walSyncedNzK
        iexists Hs.take n
        isplitr
        · iunfold walHistShLbK; iunfold walHistShLbK at HsLb
          iapply monoListLbOwn_le (Hs.take n) (List.take_prefix n Hs) $$ HsLb
        isplitr
        · rw [List.length_take, Nat.min_eq_left Hho.1.1]; iexact Hsy
        · ipureintro; exact hz
    iunfold walCommitLb; iexact Hcl'

/-- **The stop's take** (`rnDurK_take.law`). -/
theorem rnDurK_take_law_holds : rnDurK_take.law (GF := GF) := by
  intro γn id νk h v Hpn
  iintro #Hinv Hnc Hlc Hst Hap Hvw
  iunfold rnWalViewK at Hvw
  iunfold rnWalViewKF at Hvw
  icases Hvw with ⟨%fl, Hv, Hok⟩
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, #Hacc⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (Hb | ⟨Hst', -, -, -⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Hst Hst'
  iunfold rnDurBodyK at Hb
  icases Hb with ⟨%vk, %σ, %Hs, %n, %fv, Hv0, -, Htn, Hr, -, #Hsc, -, #Hhc, -, #Hbr, %Hp, Hraft, -⟩
  icombine Hv Hv0 gives %Hag
  have Hvv : (v, none) = vk := (Prod.mk.inj Hag.2).1
  have Hff : fl = fv := (Prod.mk.inj Hag.2).2
  subst Hvv Hff
  obtain ⟨Hview, -, ⟨Hhok, -, Hsp⟩, Hrk, -⟩ := Hp
  -- (item 3, 2026-11-28) the history's dangling snapshot records valid, for the stop image
  ihave #Hdg := walHistCertsK_dangling_all γn.cl (γn.snapLoc id) νk.sd Hs n Hhok.1 $$ Hhc
  icases Hraft with (⟨HrS, -⟩ | ⟨Hcr, -⟩)
  try dsimp only [durOf]
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod dghostVar_persist νk.tkn 1 () $$ Htn with #Htn
  imod Hclose $$ [Hst Hap Hok] with -
  · inext; iright; iframe Hst Hap Hok Htn
  -- (ledger 2026-12-12 "the WAL's generic owner") the history's authority, from the owner's take clause
  iunfold walHistAccK at Hacc
  icases Hacc with ⟨-, -, -, #Htake⟩
  imod Htake $$ %⊤ %Hs [] Hr with Hr
  · ipureintro; exact fun _ _ => CoPset.mem_full
  have hr : recsOf v σ = σ := by unfold recsOf; rw [Hpn]
  rw [hr] at *
  imodintro
  iframe Hnc HrS
  isplitr
  · iunfold rnTakenK; iexact Htn
  iunfold rnBaseRowK at Hbr
  icases Hbr with ⟨#Hbi, -⟩
  iexists σ, Hs
  rw [hr]
  iframe Hsc Hr Hdg Hbi
  isplitr
  · ipureintro
    refine ⟨histReadsK_fold Hrk Hpn, histReadsK_commitLe Hrk, Hhok.2.2.2.1.1, ?_, Hhok.2.2.2.2.2, Hsp⟩
    -- (R3-31) the reader's commit-le of the whole history: `HistReadOk` at `j = |Hs|`
    have h := Hhok.2.2.2.1.2 Hs.length Hhok.1 (Nat.le_refl _)
    rwa [List.take_length] at h
  ipureintro
  obtain ⟨Hh, Hhs, Hb, Hc, Hag, -⟩ := Hview
  exact ⟨Hh, Hc, Hhs, Hag⟩

/-- (hF0e S3b, #84 7471796484; hNS H4, 2026-12-07: at any mask, raft's state under a later) **The allocation at a
fresh flag `f`** (`rnDurK_alloc.law`'s, the loop's half of the view at the flag `f`, which may be `true` only at the
empty history and the first start's view), at a mask `E`, with `▷ raftState` (it goes into the invariant's body only:
for a lender that holds raft's state in an invariant, the keep slot's `.first false` row, `srvKeepFirst_lendN`).
(v6 §2.2 step 2, item 6) The history's share allocated at `Hs`: one half in the body, the other with the history's
authority in a generic owner (companion `True`), whose access law the invariant has. -/
theorem rnDurK_allocFE (E : CoPset) (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF) (h : WalH GF)
    (σ : StorContents) (Hs : WalHist) (n : Nat) (v : WalView) (f : Bool) (bc : IProp GF)
    (hf : f = true → Hs = [] ∧ ((v, none) : WalViewK) = (walView0, none))
    (Hv : ViewOk v σ) (Hbl : σ.b ≤ v.l.length) (Hpn : v.pend = none) (_Hda : DurAgrees v.S v.l)
    (Hho : HistOkK (v, none) Hs n) (Hrd : HistReads σ Hs) (Hfloor : walBootOrAnchor γn.cl.bootLen Hs n) :
    ⊢ walHistH h Hs true -∗ walSnapCert γn.cl σ -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) -∗
      walHistCertsK γn.cl (γn.snapLoc id) sd Hs n -∗ isCommittedLogLb γn.cl v.l -∗ ▷ raftState γn.cl id v.S -∗
      walReadsCommitted γn.cl sd 0 Hs -∗ walBcK bc Hs ={E}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.bc = bc ∧ νk.ab = (fun _ _ => iprop(True)) ∧ νk.rk = 0⌝ ∗
        rnDurInvK γn id νk h ∗ rnWalViewKF νk (v, none) f ∗
        token νk.ν.stop ∗ token νk.ν.app ∗ walCommitLb νk.ν v.l ∗ token νk.tk := by
  iintro Hr #Hsc #Hsy #Hhc #Hl HrS #Hrc #Hbc
  imod (ghostVar_alloc (GF := GF) ((((v, none) : WalViewK), f) : WalViewK × Bool)) with ⟨%γv, Hvw⟩
  imod (mono_list_own_alloc (GF := GF) v.l) with ⟨%γc, Hca, #Hcl⟩
  imod (token_alloc (GF := GF)) with ⟨%γo, Ho⟩
  imod (token_alloc (GF := GF)) with ⟨%γs, Hs'⟩
  imod (token_alloc (GF := GF)) with ⟨%γa, Ha⟩
  imod (token_alloc (GF := GF)) with ⟨%γk, Hk⟩
  imod (dghostVar_alloc (GF := GF) ()) with ⟨%γt, Ht⟩
  -- (C11) the WAL slot, unhanded
  imod (dghostVar_alloc (GF := GF) (none : Option (GName × Robust.WalMeta))) with ⟨%γu, Hu⟩
  -- (I-W; G5) the keep's commit bound, at 0
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γb, Hb, -⟩
  -- (v6 §2.2 step 2) the history's share, its halves the body's and the owner's
  imod (mono_list_own_alloc (GF := GF) Hs) with ⟨%γh, Hsh, -⟩
  ihave Hsh : walHistShK γh 1 Hs $$ [Hsh]
  · iunfold walHistShK; iexact Hsh
  icases (walHistShK_split_half (GF := GF) γh Hs).1 $$ Hsh with ⟨Hsh1, Hsh2⟩
  imod (walHistInvK_alloc E h γh (fun _ _ => iprop(True)) Hs 0) $$ Hr Hsh2 [] with #Hown
  · itrivial
  icases (ghostVar_split_half γv 1 ((((v, none) : WalViewK), f) : WalViewK × Bool)).1 $$ Hvw with ⟨Hv1, Hv2⟩
  let νk : WalNamesK GF :=
    ⟨⟨h, γv, γc, γo, γs, γa⟩, γk, x, γt, sd, γu, γb, γh, fun _ _ => iprop(True), bc, 0⟩
  ihave Hca : walCmK νk (entL ((v, none) : WalViewK)) $$ [Hca]
  · rw [show entL ((v, none) : WalViewK) = v.l from rfl]; iunfold walCmK; ileft; iexact Hca
  have hr : recsOf v σ = σ := by unfold recsOf; rw [Hpn]
  imod (inv_alloc rnDurKN E iprop(rnDurBodyK γn id νk h ∨
      (token νk.ν.stop ∗ token νk.ν.app ∗ token νk.ν.ok ∗ dghostVar νk.tkn DFrac.discard ())))
    $$ [Hv1 Hca Ht Hsh1 HrS Hu Hb] with #Hinv
  · inext
    ileft
    iunfold rnDurBodyK
    iexists (v, none), σ, Hs, n, f
    rw [hr]
    rw [show entL ((v, none) : WalViewK) = v.l from rfl]
    iframe Hv1 Hca Ht Hsh1 Hsc Hsy Hhc Hrc Hbc
    isplitr
    · ipureintro; exact hf
    isplitr
    · iunfold rnLogLbsK; iframe Hl
    isplitr
    · iapply rnBaseRowK_none (γn.snapLoc id) v σ Hbl Hpn
    isplitr
    · ipureintro; exact ⟨Hv, fun _ _ _ hp => by simp at hp, Hho, histReadsK_of_none Hpn Hrd, Hfloor⟩
    isplitl [HrS]
    · ileft
      simp only [durOf]
      isplitl [HrS]
      · iexact HrS
      · iunfold rnPendK; itrivial
    · isplitl [Hu]
      · iunfold walSlotK; ileft; iframe Hu; ipureintro; rfl
      · iunfold walCommitK; iexists 0; iframe Hb; ipureintro; exact Or.inl rfl
  ihave #Hacc := walHistInvK_acc h γh (fun _ _ => iprop(True)) γn.cl sd 0 walAbPairOk_true
    (hT := fun _ _ => inferInstanceAs (Timeless iprop(True))) $$ Hown
  imodintro
  iexists νk
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  iunfold rnDurInvK
  iframe Hinv Hs' Ha Hk Hacc
  isplitr
  · ipureintro; rfl
  isplitl [Hv2 Ho]
  · iunfold rnWalViewKF; iframe Hv2 Ho
  iunfold walCommitLb; iexact Hcl

/-- (hF0e S3b) **The allocation at a fresh flag `f`** at `⊤`, raft's state now (`rnDurK_allocFE`). -/
theorem rnDurK_allocF (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF) (h : WalH GF)
    (σ : StorContents) (Hs : WalHist) (n : Nat) (v : WalView) (f : Bool) (bc : IProp GF)
    (hf : f = true → Hs = [] ∧ ((v, none) : WalViewK) = (walView0, none))
    (Hv : ViewOk v σ) (Hbl : σ.b ≤ v.l.length) (Hpn : v.pend = none) (Hda : DurAgrees v.S v.l)
    (Hho : HistOkK (v, none) Hs n) (Hrd : HistReads σ Hs) (Hfloor : walBootOrAnchor γn.cl.bootLen Hs n) :
    ⊢ walHistH h Hs true -∗ walSnapCert γn.cl σ -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) -∗
      walHistCertsK γn.cl (γn.snapLoc id) sd Hs n -∗ isCommittedLogLb γn.cl v.l -∗ raftState γn.cl id v.S -∗
      walReadsCommitted γn.cl sd 0 Hs -∗ walBcK bc Hs ={⊤}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.bc = bc ∧ νk.ab = (fun _ _ => iprop(True)) ∧ νk.rk = 0⌝ ∗
        rnDurInvK γn id νk h ∗ rnWalViewKF νk (v, none) f ∗
        token νk.ν.stop ∗ token νk.ν.app ∗ walCommitLb νk.ν v.l ∗ token νk.tk := by
  iintro Hr #Hsc #Hsy #Hhc #Hl HrS #Hrc #Hbc
  iapply rnDurK_allocFE ⊤ γn id x sd h σ Hs n v f bc hf Hv Hbl Hpn Hda Hho Hrd Hfloor $$ Hr Hsc Hsy Hhc Hl [HrS] Hrc Hbc
  inext; iexact HrS

/-- **The allocation** (`rnDurK_alloc.law`): `rnDurK_allocF` at the flag `false`. -/
theorem rnDurK_alloc_law_holds : rnDurK_alloc.law (GF := GF) := by
  intro γn id x sd h σ Hs n v bc Hv Hbl Hpn Hda Hho Hrd Hfloor
  iintro Hr #Hsc #Hsy #Hhc #Hl HrS #Hrc #Hbc
  imod rnDurK_allocF γn id x sd h σ Hs n v false bc (fun h => by cases h) Hv Hbl Hpn Hda Hho Hrd Hfloor
    $$ Hr Hsc Hsy Hhc Hl HrS Hrc Hbc with ⟨%νk, %Hx, #Hinv, Hv, Hst, Hap, #Hlb, Htk⟩
  imodintro
  iexists νk
  iframe Hinv Hst Hap Hlb Htk
  isplitr; · ipureintro; exact Hx
  iunfold rnWalViewK; iexists false; iexact Hv

/-- (C9) **The allocation at a restart, the slot handed** (`rnDurK_allocH.law`): `rnDurK_allocFE`'s allocation at
the flag `false`, the slot's name allocated at the handed pair and discarded, the WAL's abstract state split: the
slot's half at the synced count, the owner's half its companion (`walAbsPartK`). -/
theorem rnDurK_allocH_law_holds : rnDurK_allocH.law (GF := GF) := by
  intro γn id x sd h σ Hs n v γw md c0 bc Hv Hbl Hpn Hda Hho Hrd Hfloor hc0
  iintro Hr #Hsc #Hsy #Hhc #Hl HrS #Hrc Hg #Hbc
  imod (ghostVar_alloc (GF := GF) ((((v, none) : WalViewK), false) : WalViewK × Bool)) with ⟨%γv, Hvw⟩
  imod (mono_list_own_alloc (GF := GF) v.l) with ⟨%γc, Hca, #Hcl⟩
  imod (token_alloc (GF := GF)) with ⟨%γo, Ho⟩
  imod (token_alloc (GF := GF)) with ⟨%γs, Hs'⟩
  imod (token_alloc (GF := GF)) with ⟨%γa, Ha⟩
  imod (token_alloc (GF := GF)) with ⟨%γk, Hk⟩
  imod (dghostVar_alloc (GF := GF) ()) with ⟨%γt, Ht⟩
  -- the WAL slot, handed at `(γw, md)`
  imod (dghostVar_alloc (GF := GF) (some (γw, md) : Option (GName × Robust.WalMeta))) with ⟨%γu, Hu⟩
  imod (dghostVar_persist γu 1 _) $$ Hu with #Hu
  -- (I-W; G5) the keep's commit bound, at `c0`
  imod (mono_nat_own_alloc (GF := GF) c0) with ⟨%γb, Hb, #Hblb⟩
  -- (v6 §2.2 step 2) the history's share and the abstract state, each split between the body and the owner
  imod (mono_list_own_alloc (GF := GF) Hs) with ⟨%γh, Hsh, -⟩
  ihave Hsh : walHistShK γh 1 Hs $$ [Hsh]
  · iunfold walHistShK; iexact Hsh
  icases (walHistShK_split_half (GF := GF) γh Hs).1 $$ Hsh with ⟨Hsh1, Hsh2⟩
  unfold Robust.walAbsOfHist
  icases (ghostVar_split_half γw 1 _).1 $$ Hg with ⟨Hg1, Hg2⟩
  have hcn : (Robust.walNz (Hs.take n)).length ≤ (Robust.walNz Hs).length := walNz_take_le Hs n
  imod (walHistInvK_alloc ⊤ h γh (walAbsPartK γw md) Hs (Robust.walNz (Hs.take n)).length) $$ Hr Hsh2 [Hg2]
    with #Hown
  · iunfold walAbsPartK; iframe Hg2; ipureintro; exact hcn
  icases (ghostVar_split_half γv 1 ((((v, none) : WalViewK), false) : WalViewK × Bool)).1 $$ Hvw with ⟨Hv1, Hv2⟩
  let νk : WalNamesK GF := ⟨⟨h, γv, γc, γo, γs, γa⟩, γk, x, γt, sd, γu, γb, γh, walAbsPartK γw md, bc, 0⟩
  ihave Hca : walCmK νk (entL ((v, none) : WalViewK)) $$ [Hca]
  · rw [show entL ((v, none) : WalViewK) = v.l from rfl]; iunfold walCmK; ileft; iexact Hca
  have hr : recsOf v σ = σ := by unfold recsOf; rw [Hpn]
  imod (inv_alloc rnDurKN ⊤ iprop(rnDurBodyK γn id νk h ∨
      (token νk.ν.stop ∗ token νk.ν.app ∗ token νk.ν.ok ∗ dghostVar νk.tkn DFrac.discard ())))
    $$ [Hv1 Hca Ht Hsh1 HrS Hg1 Hb] with #Hinv
  · inext
    ileft
    iunfold rnDurBodyK
    iexists (v, none), σ, Hs, n, false
    rw [hr]
    rw [show entL ((v, none) : WalViewK) = v.l from rfl]
    iframe Hv1 Hca Ht Hsh1 Hsc Hsy Hhc Hrc Hbc
    isplitr
    · ipureintro; exact fun h => by cases h
    isplitr
    · iunfold rnLogLbsK; iframe Hl
    isplitr
    · iapply rnBaseRowK_none (γn.snapLoc id) v σ Hbl Hpn
    isplitr
    · ipureintro; exact ⟨Hv, fun _ _ _ hp => by simp at hp, Hho, histReadsK_of_none Hpn Hrd, Hfloor⟩
    isplitl [HrS]
    · ileft
      simp only [durOf]
      isplitl [HrS]
      · iexact HrS
      · iunfold rnPendK; itrivial
    · isplitl [Hg1]
      · iunfold walSlotK; iright; iright; iexists γw, md
        iunfold walHandedK; iframe Hu
        isplitr
        · ipureintro; rfl
        iexists (Robust.walNz (Hs.take n)).length
        iframe Hg1
        ipureintro; exact Nat.le_refl _
      · iunfold walCommitK; iexists c0; iframe Hb; ipureintro; exact hc0
  ihave #Hacc := walHistInvK_acc h γh (walAbsPartK γw md) γn.cl sd 0 (walAbPairOk_part γw md)
    (hT := fun _ _ => inferInstance) $$ Hown
  imodintro
  iexists νk
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  iunfold rnDurInvK
  iframe Hinv Hs' Ha Hk Hacc
  isplitr
  · ipureintro; rfl
  isplitl [Hv2 Ho]
  · iunfold rnWalViewK; iexists false; iunfold rnWalViewKF; iframe Hv2 Ho
  isplitr
  · iunfold walCommitLb; iexact Hcl
  isplitr
  · iunfold walHandedK; iexact Hu
  iunfold rnCommitLb; iexact Hblb

/-- I-W. A durably synced prefix mints the same commit receipt for either writer.
The apply token and the loop's token both exclude the stop's taken state. -/
theorem rnDurK_syncedCommit (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF)
    (t : GName) (ht : t = νk.ν.app ∨ t = νk.ν.ok) (Hp : WalHist) (σp : StorContents)
    (hrp : walRead Hp = some σp) :
    letI := srvStor (GF := GF) γn;
    ⊢ rnDurInvK γn id νk h -∗ notCrashed -∗ £ 1 -∗ token t -∗ walHistShLbK νk.γs Hp -∗
      (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc Hp.length) ={⊤}=∗
      notCrashed ∗ token t ∗ rnCommitLb νk.γc σp.commit := by
  letI := srvStor (GF := GF) γn
  iintro #Hinv Hnc Hlc Htok #HpLb #Hsy'
  iunfold rnDurInvK at Hinv
  icases Hinv with ⟨-, #Hinv, -⟩
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (Hb | ⟨Hs', Ha', Hok', Htn'⟩)
  rotate_left
  · iexfalso
    rcases ht with rfl | rfl
    · iapply token_exclusive $$ Htok Ha'
    · iapply token_exclusive $$ Htok Hok'
  iunfold rnDurBodyK at Hb
  icases Hb with ⟨%vk, %σ, %Hs, %n, %fv, Hv0, Hcm, Htn, Hr, Hhh, #Hsc, #Hsy, #Hhc, #Hlb, #Hbr, %Hp, Hraft, #Hrc, #Hbc, Hslot⟩
  obtain ⟨Hview, Hpo, Hho, Hrk, Hfloor⟩ := Hp
  ihave %hpre := walHistShK_lb_agree νk.γs _ Hs Hp $$ Hr HpLb
  have hlen : Hp.length ≤ Hs.length := hpre.length_le
  have hnl : n ≤ Hs.length := Hho.1.1
  let n' := max n Hp.length
  have hnn : n ≤ n' := Nat.le_max_left _ _
  have hn' : n' ≤ Hs.length := Nat.max_le.2 ⟨hnl, hlen⟩
  have Hho' : HistOkK vk Hs n' := histOk_raise Hho hnn hn'
  have htk : Hs.take Hp.length = Hp := by
    obtain ⟨t, rfl⟩ := hpre; simp
  have hcb : CommitBndK Hs n' σp.commit :=
    commitBndK_mono (Hs := Hs) (n := Hp.length) (commitBndK_read (by rw [htk]; exact hrp))
      (List.prefix_refl _) hlen (Nat.le_max_right _ _) hn' Hho.1.2.2.2.2.2
      (let ⟨σ0, h0, _⟩ := Hho'.1.2.2.1 n' (Nat.le_refl _) hn'; ⟨σ0, h0⟩)
  ihave #Hhc' := walHistCertsK_mono γn.cl (γn.snapLoc id) νk.sd Hs n n' hnn $$ Hhc
  icases Hslot with ⟨Hslot, Hcmt⟩
  imod (walCommitK_raise νk Hs Hs n n' σp.commit (commitBndK_step Hho Hho' (List.prefix_refl _) hnn) hcb)
    $$ [Hcmt Hnc] with ⟨Hcmt, Hnc, #HcLb⟩
  · iframe Hcmt Hnc
  ihave Hslot : ▷ walSlotK γn.cl νk Hs n' $$ [Hslot]
  · inext; iapply walSlotK_raise γn.cl νk Hs n n' hnn hnl $$ Hslot
  imod Hclose $$ [Hv0 Hcm Htn Hr Hhh Hraft Hslot Hcmt] with -
  · inext; ileft; iunfold rnDurBodyK
    iexists vk, σ, Hs, n', fv
    iframe Hv0 Hcm Htn Hr Hhh Hsc Hhc' Hlb Hbr Hraft Hslot Hcmt Hrc Hbc
    isplitr
    · rcases Nat.le_total n Hp.length with hle | hle
      · show iprop(_); rw [show n' = Hp.length from Nat.max_eq_right hle]; iexact Hsy'
      · show iprop(_); rw [show n' = n from Nat.max_eq_left hle]; iexact Hsy
    ipureintro; exact ⟨Hview, Hpo, Hho', Hrk, walBootOrAnchor_hist Hfloor Hho Hho' (List.prefix_refl _) (by first | exact hnn | exact Nat.le_refl _ | exact Nat.le_max_left _ _) (fun h => h)⟩
  imodintro
  iframe Hnc Htok HcLb

/-- (I-W; G5, ledger d772f26b3d) **Minting a durable-commit lower bound** (`rnDurK_commitLb.law`): the synced mark
raised to the prefix's length (`histOk_raise`), the commit bound to the prefix's read commit (`walCommitK_raise`). -/
theorem rnDurK_commitLb_law_holds : rnDurK_commitLb.law (GF := GF) := by
  intro γn id νk h vk0 Hp σp hrp
  letI := srvStor (GF := GF) γn
  iintro #Hinv Hnc Hlc Hvw #HpLb #Hsy'
  iunfold rnWalViewK at Hvw
  iunfold rnWalViewKF at Hvw
  icases Hvw with ⟨%fl, Hv, Hok⟩
  imod rnDurK_syncedCommit γn id νk h νk.ν.ok (Or.inr rfl) Hp σp hrp
    $$ Hinv Hnc Hlc Hok HpLb Hsy' with ⟨Hnc, Hok, #HcLb⟩
  imodintro
  iframe Hnc HcLb
  iunfold rnWalViewK; iexists fl; iunfold rnWalViewKF; iframe Hv Hok

/-- (P5) **The crash-aware durability's allocation at a first start** (`rnDurK_alloc.law` at `walFresh`,
the empty history, `walView0`): the invariant over the fresh records, raft's state at `RaftState.init`. -/
theorem rnDurK_alloc_fresh (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF) (h : WalH GF)
    (bc : IProp GF) :
    ⊢ walHistH h [] true -∗ raftState γn.cl id RaftState.init ={⊤}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h ∧ νk.bc = bc ∧ νk.ab = (fun _ _ => iprop(True)) ∧ νk.rk = 0⌝ ∗
        rnDurInvK γn id νk h ∗
        rnWalViewKF νk rnViewK0 true ∗ token νk.ν.stop ∗ token νk.ν.app ∗ walCommitLb νk.ν [] ∗
        token νk.tk := by
  have hv : ViewOk walView0 walFresh :=
    ⟨walFresh_holds, rfl, Nat.le_refl _, Nat.zero_le _, fun i e _ he => by simp at he,
      fun m hm => by simp at hm⟩
  have hok : HistOkK (walView0, none) [] 0 := histOk_fresh hv.1
  iintro Hr HrS
  icases walHistH_synced0 h _ _ $$ Hr with ⟨Hr, #Hsy⟩
  ihave #Hc := walSnapCert_fresh (GF := GF) γn.cl
  ihave #Hhc : walHistCertsK γn.cl (γn.snapLoc id) sd [] 0 $$ []
  · iapply walHistCertsK_alloc γn.cl (γn.snapLoc id) sd [] walFresh histReads_fresh
    iframe Hc
    isplitl
    · iunfold walSnapDur; ileft; ipureintro; rfl
    · iapply walDanglingValid_nil γn.cl (γn.snapLoc id)
  ihave #Hl := isCommittedLogLb_nil (GF := GF) γn.cl
  ihave #Hrc := walReadsCommitted_nil (GF := GF) γn.cl sd
  ihave #Hbc : walBcK bc [] $$ []
  · iunfold walBcK; ileft; ipureintro; rfl
  imod rnDurK_allocF γn id x sd h walFresh [] 0 walView0 true bc (fun _ => ⟨rfl, rfl⟩) hv (Nat.le_refl _) rfl
    hv.2.2.2.2.1 hok histReads_fresh (walBootOrAnchor_start _)
    $$ Hr Hc Hsy Hhc Hl HrS Hrc Hbc with ⟨%νk, %Hx, #Hinv, Hv, Hst, Hap, #Hlb, Htk⟩
  ihave #Hinv' := Hinv
  iunfold rnDurInvK at Hinv'
  icases Hinv' with ⟨%Hh, -⟩
  imodintro
  iexists νk
  iframe Hinv Hv Hst Hap Hlb Htk
  ipureintro; exact ⟨Hx.1, Hx.2.1, Hh, Hx.2.2⟩

/-- (hNS H4, 2026-12-07) **`rnDurK_alloc_fresh` at any mask, from its inputs under a later**: a lender's
invariant (the keep slot's `.first false false true` row, `srvKeepFirst_lendN`) gives them later-ed; the WAL's
history is ghost (timeless), raft's state goes into the invariant's body only. -/
theorem rnDurK_alloc_freshE (E : CoPset) (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF)
    (h : WalH GF) (bc : IProp GF) :
    ⊢ ▷ walHistH h [] true -∗ ▷ raftState γn.cl id RaftState.init ={E}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h ∧ νk.bc = bc ∧ νk.ab = (fun _ _ => iprop(True)) ∧ νk.rk = 0⌝ ∗
        rnDurInvK γn id νk h ∗
        rnWalViewKF νk rnViewK0 true ∗ token νk.ν.stop ∗ token νk.ν.app ∗ walCommitLb νk.ν [] ∗
        token νk.tk := by
  have hv : ViewOk walView0 walFresh :=
    ⟨walFresh_holds, rfl, Nat.le_refl _, Nat.zero_le _, fun i e _ he => by simp at he,
      fun m hm => by simp at hm⟩
  have hok : HistOkK (walView0, none) [] 0 := histOk_fresh hv.1
  iintro >Hr HrS
  icases walHistH_synced0 h _ _ $$ Hr with ⟨Hr, #Hsy⟩
  ihave #Hc := walSnapCert_fresh (GF := GF) γn.cl
  ihave #Hhc : walHistCertsK γn.cl (γn.snapLoc id) sd [] 0 $$ []
  · iapply walHistCertsK_alloc γn.cl (γn.snapLoc id) sd [] walFresh histReads_fresh
    iframe Hc
    isplitl
    · iunfold walSnapDur; ileft; ipureintro; rfl
    · iapply walDanglingValid_nil γn.cl (γn.snapLoc id)
  ihave #Hl := isCommittedLogLb_nil (GF := GF) γn.cl
  ihave #Hrc := walReadsCommitted_nil (GF := GF) γn.cl sd
  ihave #Hbc : walBcK bc [] $$ []
  · iunfold walBcK; ileft; ipureintro; rfl
  imod rnDurK_allocFE E γn id x sd h walFresh [] 0 walView0 true bc (fun _ => ⟨rfl, rfl⟩) hv (Nat.le_refl _) rfl
    hv.2.2.2.2.1 hok histReads_fresh (walBootOrAnchor_start _) $$ Hr Hc Hsy Hhc Hl HrS Hrc Hbc
    with ⟨%νk, %Hx, #Hinv, Hv, Hst, Hap, #Hlb, Htk⟩
  ihave #Hinv' := Hinv
  iunfold rnDurInvK at Hinv'
  icases Hinv' with ⟨%Hh, -⟩
  imodintro
  iexists νk
  iframe Hinv Hv Hst Hap Hlb Htk
  ipureintro; exact ⟨Hx.1, Hx.2.1, Hh, Hx.2.2⟩

theorem walLastHS_restartHist (I : WalHist) : walLastHS (walRestartHist I) = walLastHS I := by
  unfold walRestartHist; split
  · exact walLastHS_snoc_drop _ _
  · rfl

theorem walRestartHist_snap_mem {I : WalHist} {m : SnapshotMetadataM} {al : Bool}
    (h : WalOpG.snap m al ∈ walRestartHist I) : WalOpG.snap m al ∈ I := by
  unfold walRestartHist at h; split at h
  · rcases List.mem_append.1 h with h | h
    · exact h
    · simp at h
  · exact h

/-- (R3-38) **The restart's drop record keeps the dangling records valid** (it adds no snapshot record and
keeps the last saved commit). -/
theorem walDanglingValid_restartHist (cl : Cluster) (sl : Option GName) (Hs : WalHist) :
    walDanglingValid (GF := GF) cl sl Hs ⊢ walDanglingValid cl sl (walRestartHist Hs) := by
  iintro #H
  iunfold walDanglingValid at H
  iunfold walDanglingValid
  imodintro
  iintro %m %al %hm
  iapply H
  ipureintro
  rw [walLastHS_restartHist] at hm
  refine ⟨?_, hm.2⟩
  have hmem := hm.1
  unfold walRestartHist at hmem
  split at hmem
  · rcases walLive_snap_append_cases hmem with h | h
    · exact h
    · simp at h
  · exact hmem

/-- (P5, 2026-11-25) **What the restarted server takes from `wal.restartOk`** (`wal.restartOk_start`'s
crash-aware form): the open WAL `h` at `w`, the restart's handover of its records (`rnRestartWal`, for
the crash-aware durability `bootstrappedRaft.newRaftNode` allocates), the records within the restart's
view `⟨S, σ.hs, none, l₀⟩` (`viewOk_restart`: `l₀` committed, reaching the records' base, the durable
log of the stop image agreeing with it), the image's WAL slot given back, and what `NewStorage` and
`Close` take. (v6 §2.2 step 2, item 7) The handover is at the files' level: the history's authority with the
facts `rnRestartWal` takes; the restart store (step 4) splits it into the owner's and the share. -/
theorem wal.restartOk_startRK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id cid : w64)
    (w : Loc) (σ : StorContents) (Hs : WalHist) (cl : Cluster) (sl : Option GName) (S : RaftState) (i : w64)
    (l₀ : List LogEntry) (hl : l₀.length = σ.b) (hidx : walIdxLe (2 ^ 61 - 1) Hs)
    (hcle : walCommitLe Hs) (hmono : walCommitMono Hs) (hsp : SnapPos Hs) :
    wal.restartOk (GF := GF) cfg id cid w σ Hs ∗ wal.stopImage cl S σ i ∗ isCommittedLogLb cl l₀ ∗
      walDanglingValid cl sl Hs ⊢
      ∃ h : WalH GF, ⌜h.w = w⌝ ∗
        (∃ Hs' : WalHist, walHistH h Hs' true ∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc Hs'.length) ∗
          ⌜walIdxLe (2 ^ 61 - 1) Hs' ∧ walRead Hs' = some σ ∧ walCommitLe Hs' ∧ walCommitMono Hs' ∧
            walNoDangling Hs' ∧ SnapPos Hs'⌝ ∗ walDanglingValid cl sl Hs') ∗ ⌜ViewOkB ⟨S, σ.hs, none, l₀⟩ σ⌝ ∗
        wal.stopImage cl S σ i ∗ storage.walOpen h 1 ∗ walMetaIs h id cid ∗ walPurgeRight h ∗
        ⌜h.dir = cfg.DedicatedWALDir'⌝ ∗
        -- (AR-10 graceful rows, option A, 2026-12-03) the WAL area's share (`wal.restartOk_startK`'s)
        (∃ qp, walAreaHeld h.toWalA qp) := by
  iintro ⟨Hro, Hsi, #Hl0, #Hdg⟩
  icases wal.restartOk_startK cfg id cid w σ Hs $$ Hro with ⟨%h, %Hw, Hr, #Hsy, %Hp, Ho, Hm, Hpg, %Hd, Ha⟩
  obtain ⟨hrd, hrf⟩ := Hp
  -- (item 2, 2026-11-28) the index bound `hidx` is the image's files' (`walFilesC`), passed by the caller;
  -- (row 3, 2026-11-29) so is the commit-le `hcle`. The reads above the last saved commit (`HistReads`)
  -- are the allocation's (`rnRestartAllocK_law_holds`), no longer the handover's.
  icases wal.stopImage_elim cl S σ i $$ Hsi with ⟨%HsI, #Hcert, ⟨%l', #Hl', %Hl'b, %Hag⟩⟩
  icases isCommittedLogLb_agree cl l₀ l' $$ [$Hl0 $Hl'] with %Hpre
  have hpre : l₀ <+: l' := by
    rcases Hpre with h | h
    · exact h
    · have := h.length_le
      have heq : l' = l₀ := h.eq_of_length (by omega)
      rw [heq]; exact List.prefix_refl _
  have hag0 : DurAgrees S l₀ := durAgrees_prefix S l₀ l' hpre Hag
  have hv : ViewOkB ⟨S, σ.hs, none, l₀⟩ σ :=
    viewOk_restart S σ l₀ HsI.1 (by omega) (by rw [hl]; exact hrf.2.2.1) hag0
  ihave Hsi2 := wal.stopImage_intro cl S σ i HsI.1 HsI.2 hrf $$ [Hcert Hl']
  · iframe Hcert
    iexists l'
    iframe Hl'
    ipureintro; exact ⟨Hl'b, Hag⟩
  iexists h
  isplitr
  · ipureintro; exact Hw
  -- (R3-38) the handover's history is the one after bootstrap's drop record (`walRestartHist`), whose
  -- facts the files' history's give (`walIdxLe_restartHist`, `walCommitLe_restartHist`,
  -- `walCommitMono_restartHist`, `walDanglingValid_restartHist`)
  ihave #Hdg' := walDanglingValid_restartHist cl sl Hs $$ Hdg
  isplitl [Hr]
  · iexists walRestartHist Hs
    iframe Hr Hsy Hdg'
    ipureintro
    exact ⟨walIdxLe_restartHist.2 hidx, hrd, (walCommitLe_restartHist Hs).2 hcle,
      walCommitMono_restartHist hmono, walNoDangling_restartHist hmono, SnapPos_restartHist hsp⟩
  isplitr
  · ipureintro; exact hv
  iframe Hsi2 Ho Hm Hpg Ha
  ipureintro; exact Hd

/-- (P5) **`rnRestartAllocK.law`** (the isolated restart step): `rnDurK_alloc.law` at the restart's
records, with `histOk_restart`. (P5-RESTART, option (B), 2026-11-26: until then a `sorry` for the
certificates of the restarted history's snapshot records, `walHistCerts`, which the restart slot does not
carry) The invariant's certificates start at the restarted history's end, from the restart read's own
certificate (`walHistCertsK_alloc`). -/
theorem rnRestartAllocK_law_holds : rnRestartAllocK.law (GF := GF) := by
  intro γn id x sd h σ S l₀ γh γw md bc k hv Hfloor
  iintro Hw #Hacc #Hbc0 #Hc #Hd #Hl HrS
  iunfold rnRestartWal at Hw
  icases Hw with ⟨%Hs, %c, Hsh, Hab, #Hsy, %Hp, #Hdg, #Hrc⟩
  obtain ⟨hidx, hrd0, hcl, hcm, hnd, hsp⟩ := Hp
  -- (R3-38, item 3 closed) no dangling live snapshot record: the restart's drop record dropped them
  -- (`walNoDangling_restartHist`, in the handover)
  have hrd : HistReads σ Hs := histReads_of_noDangling hrd0 hcl hnd
  have hok : HistOkK ((⟨S, σ.hs, none, l₀⟩ : WalView), none) Hs Hs.length :=
    histOk_restart hrd0 hcl hidx hcm hv.1.1 hsp
  ihave #Hhc := walHistCertsK_alloc γn.cl (γn.snapLoc id) sd Hs σ hrd $$ [Hc Hd Hdg]
  · iframe Hc Hd Hdg
  let v : WalView := ⟨S, σ.hs, none, l₀⟩
  imod (ghostVar_alloc (GF := GF) ((((v, none) : WalViewK), false) : WalViewK × Bool)) with ⟨%γv, Hvw⟩
  imod (mono_list_own_alloc (GF := GF) v.l) with ⟨%γc, Hca, #Hcl⟩
  imod (token_alloc (GF := GF)) with ⟨%γo, Ho⟩
  imod (token_alloc (GF := GF)) with ⟨%γs, Hs'⟩
  imod (token_alloc (GF := GF)) with ⟨%γa, Ha⟩
  imod (token_alloc (GF := GF)) with ⟨%γk, Hk⟩
  imod (dghostVar_alloc (GF := GF) ()) with ⟨%γt, Ht⟩
  -- the WAL slot, handed at `(γw, md)`
  imod (dghostVar_alloc (GF := GF) (some (γw, md) : Option (GName × Robust.WalMeta))) with ⟨%γu, Hu⟩
  imod (dghostVar_persist γu 1 _) $$ Hu with #Hu
  -- (I-W; G5) the keep's commit bound, at 0
  imod (mono_nat_own_alloc (GF := GF) 0) with ⟨%γb, Hb, -⟩
  icases (ghostVar_split_half γv 1 ((((v, none) : WalViewK), false) : WalViewK × Bool)).1 $$ Hvw with ⟨Hv1, Hv2⟩
  let νk : WalNamesK GF := ⟨⟨h, γv, γc, γo, γs, γa⟩, γk, x, γt, sd, γu, γb, γh, walAbsPartK γw md, bc, k⟩
  ihave Hca : walCmK νk (entL ((v, none) : WalViewK)) $$ [Hca]
  · rw [show entL ((v, none) : WalViewK) = v.l from rfl]; iunfold walCmK; ileft; iexact Hca
  iunfold walAbsPartK at Hab
  icases Hab with ⟨Hg, %hc⟩
  imod (inv_alloc rnDurKN ⊤ iprop(rnDurBodyK γn id νk h ∨
      (token νk.ν.stop ∗ token νk.ν.app ∗ token νk.ν.ok ∗ dghostVar νk.tkn DFrac.discard ())))
    $$ [Hv1 Hca Ht Hsh HrS Hg Hb] with #Hinv
  · inext
    ileft
    iunfold rnDurBodyK
    iexists (v, none), σ, Hs, Hs.length, false
    have hr : recsOf v σ = σ := rfl
    rw [hr]
    rw [show entL ((v, none) : WalViewK) = v.l from rfl]
    iframe Hv1 Hca Ht Hsh Hc Hsy Hhc Hrc
    isplitr
    · ipureintro; exact fun h => by cases h
    isplitr
    · iunfold rnLogLbsK; iframe Hl
    isplitr
    · iapply rnBaseRowK_none (γn.snapLoc id) v σ hv.2 rfl
    isplitr
    · ipureintro; exact ⟨hv.1, fun _ _ _ hp => by simp at hp, hok, histReadsK_of_none rfl hrd, walBootOrAnchor_restart hrd0 Hfloor⟩
    isplitl [HrS]
    · ileft
      simp only [durOf]
      isplitl [HrS]
      · iexact HrS
      · iunfold rnPendK; itrivial
    isplitr
    · iunfold walBcK; iright; iexact Hbc0
    · isplitl [Hg]
      · iunfold walSlotK; iright; iright; iexists γw, md
        iunfold walHandedK; iframe Hu
        isplitr
        · ipureintro; rfl
        iexists c
        iframe Hg
        ipureintro; rw [List.take_length]; exact hc
      · iunfold walCommitK; iexists 0; iframe Hb; ipureintro; exact Or.inl rfl
  imodintro
  iexists νk
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  iunfold rnDurInvK
  iframe Hinv Hs' Ha Hacc
  isplitr
  · ipureintro; rfl
  isplitl [Hv2 Ho]
  · iunfold rnWalViewKF; iframe Hv2 Ho
  isplitr
  · iunfold walCommitLb; iexact Hcl
  isplitr
  · iunfold walHandedK; iexact Hu
  iexact Hk

/-- (member-start lead 20) **`rnRestartAllocKS.law`**: `rnRestartAllocK_law_holds` at the mask `E`, the reads' mark `0`,
and the keep's commit bound the given authority `γb` at `c0` (`CommitBndK` from `c0 ≤ σ.commit`: the history reads `σ`). -/
theorem rnRestartAllocKS_law_holds : rnRestartAllocKS.law (GF := GF) := by
  intro E γn id x sd h σ S l₀ γh γw md bc γb c0 hv Hfloor hc0
  iintro Hw #Hacc #Hbc0 #Hc #Hd #Hl HrS Hb
  iunfold rnRestartWal at Hw
  icases Hw with ⟨%Hs, %c, Hsh, Hab, #Hsy, %Hp, #Hdg, #Hrc⟩
  obtain ⟨hidx, hrd0, hcl, hcm, hnd, hsp⟩ := Hp
  -- (R3-38, item 3 closed) no dangling live snapshot record: the restart's drop record dropped them
  -- (`walNoDangling_restartHist`, in the handover)
  have hrd : HistReads σ Hs := histReads_of_noDangling hrd0 hcl hnd
  have hok : HistOkK ((⟨S, σ.hs, none, l₀⟩ : WalView), none) Hs Hs.length :=
    histOk_restart hrd0 hcl hidx hcm hv.1.1 hsp
  ihave #Hhc := walHistCertsK_alloc γn.cl (γn.snapLoc id) sd Hs σ hrd $$ [Hc Hd Hdg]
  · iframe Hc Hd Hdg
  let v : WalView := ⟨S, σ.hs, none, l₀⟩
  imod (ghostVar_alloc (GF := GF) ((((v, none) : WalViewK), false) : WalViewK × Bool)) with ⟨%γv, Hvw⟩
  imod (mono_list_own_alloc (GF := GF) v.l) with ⟨%γc, Hca, #Hcl⟩
  imod (token_alloc (GF := GF)) with ⟨%γo, Ho⟩
  imod (token_alloc (GF := GF)) with ⟨%γs, Hs'⟩
  imod (token_alloc (GF := GF)) with ⟨%γa, Ha⟩
  imod (token_alloc (GF := GF)) with ⟨%γk, Hk⟩
  imod (dghostVar_alloc (GF := GF) ()) with ⟨%γt, Ht⟩
  -- the WAL slot, handed at `(γw, md)`
  imod (dghostVar_alloc (GF := GF) (some (γw, md) : Option (GName × Robust.WalMeta))) with ⟨%γu, Hu⟩
  imod (dghostVar_persist γu 1 _) $$ Hu with #Hu
  -- (I-W; G5) the keep's commit bound: the store's boot authority, at `c0`
  icases (ghostVar_split_half γv 1 ((((v, none) : WalViewK), false) : WalViewK × Bool)).1 $$ Hvw with ⟨Hv1, Hv2⟩
  let νk : WalNamesK GF := ⟨⟨h, γv, γc, γo, γs, γa⟩, γk, x, γt, sd, γu, γb, γh, walAbsPartK γw md, bc, 0⟩
  ihave Hca : walCmK νk (entL ((v, none) : WalViewK)) $$ [Hca]
  · rw [show entL ((v, none) : WalViewK) = v.l from rfl]; iunfold walCmK; ileft; iexact Hca
  iunfold walAbsPartK at Hab
  icases Hab with ⟨Hg, %hc⟩
  imod (inv_alloc rnDurKN E iprop(rnDurBodyK γn id νk h ∨
      (token νk.ν.stop ∗ token νk.ν.app ∗ token νk.ν.ok ∗ dghostVar νk.tkn DFrac.discard ())))
    $$ [Hv1 Hca Ht Hsh HrS Hg Hb] with #Hinv
  · inext
    ileft
    iunfold rnDurBodyK
    iexists (v, none), σ, Hs, Hs.length, false
    have hr : recsOf v σ = σ := rfl
    rw [hr]
    rw [show entL ((v, none) : WalViewK) = v.l from rfl]
    iframe Hv1 Hca Ht Hsh Hc Hsy Hhc Hrc
    isplitr
    · ipureintro; exact fun h => by cases h
    isplitr
    · iunfold rnLogLbsK; iframe Hl
    isplitr
    · iapply rnBaseRowK_none (γn.snapLoc id) v σ hv.2 rfl
    isplitr
    · ipureintro; exact ⟨hv.1, fun _ _ _ hp => by simp at hp, hok, histReadsK_of_none rfl hrd, walBootOrAnchor_restart hrd0 Hfloor⟩
    isplitl [HrS]
    · ileft
      simp only [durOf]
      isplitl [HrS]
      · iexact HrS
      · iunfold rnPendK; itrivial
    isplitr
    · iunfold walBcK; iright; iexact Hbc0
    · isplitl [Hg]
      · iunfold walSlotK; iright; iright; iexists γw, md
        iunfold walHandedK; iframe Hu
        isplitr
        · ipureintro; rfl
        iexists c
        iframe Hg
        ipureintro; rw [List.take_length]; exact hc
      · iunfold walCommitK; iexists c0; iframe Hb; ipureintro
        exact Or.inr ⟨σ, by rw [List.take_length]; exact hrd0, hc0⟩
  imodintro
  iexists νk
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  iunfold rnDurInvK
  iframe Hinv Hs' Ha Hacc
  isplitr
  · ipureintro; rfl
  isplitl [Hv2 Ho]
  · iunfold rnWalViewKF; iframe Hv2 Ho
  isplitr
  · iunfold walCommitLb; iexact Hcl
  isplitr
  · iunfold walHandedK; iexact Hu
  iexact Hk

/-- `walSaveH.law` is the contract's `Save` (`walSaveHist_spec`, over the history). -/
theorem walSaveH_law_holds : walSaveH.law (GF := GF) :=
  fun st h ss si hst sized q hp hs sl esL cs Q => walSaveHist_spec st h ss si hst sized q hp hs sl esL cs Q

/-- `walSaveSnapH.law` is the contract's `SaveSnap` (`walSaveSnapHist_spec`). -/
theorem walSaveSnapH_law_holds : walSaveSnapH.law (GF := GF) :=
  fun st h ss si hst sized q sn mp dq m al Q => walSaveSnapHist_spec st h ss si hst q sn mp dq m al Q sized

end defs

end EtcdGrove
end Perennial
