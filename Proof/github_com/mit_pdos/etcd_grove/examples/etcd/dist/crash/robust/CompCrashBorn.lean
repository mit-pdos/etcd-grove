/- Lean-first (no Rocq counterpart).

**`I_comp_crash`'s pieces, born and small** (H7-restcrash, 2026-12-09; plan
`logs/h7/restcrash/comp-crash-plan.md`, steps 1-2):

* `dataBorn_fresh`, `walClosedK_unborn`: the refutations the case split of `I_comp_crash` uses (the data body's phase
  against the member's lifecycle; the WAL store's closed arm at a not-born state).
* `compCrash_walLentCode`: a lent WAL's crash whose history comes back from the code (slot arm (ii)'s `walHistH` and
  synced mark, with `walOkFrom`), not from raft's durability invariant.

Defs tier: definitions and lemmas (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashImage

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walRepR walRep walRepC WalAbs DataAbs DataPh WalFresh DbFresh WalMeta walSaved
  dataFresh dataBorn)

section small
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **Born refutes fresh, on the data side** (the lifecycle's one-shot: discarded at `none` against an owned `some b`). -/
theorem dataBorn_fresh (γf : GName) (q : Qp) (b : DbFresh) :
    dataBorn (GF := GF) γf ∗ dataFresh γf q b ⊢ False := by
  iintro ⟨H1, H2⟩
  unfold dataBorn dataFresh
  icases dghostVar_agree γf _ _ _ _ $$ H1 H2 with %h
  cases h

/-- **A born member's data body is past the backend's move** (`dataBorn` refutes the body's `dataFresh` half at
`first`/`opened`/`moved`): what `compCrash_data` takes (`ph ≠ .first ∧ ph ≠ .opened`). -/
theorem dataBodyAt_bornPh [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] (c : Perennial.EtcdGrove.Robust.DataN) (cl : Perennial.EtcdGrove.Robust.DataCl GF)
    (g : Perennial.EtcdGrove.Robust.DataG) (d : DataAbs) (ph : DataPh) :
    ⊢ dataBorn (GF := GF) c.γf -∗ Perennial.EtcdGrove.Robust.dataBodyAt c cl g d ph -∗
      ⌜ph ≠ .first ∧ ph ≠ .opened ∧ ph ≠ .moved⌝ ∗ Perennial.EtcdGrove.Robust.dataBodyAt c cl g d ph := by
  iintro #Hb Hbody
  cases ph with
  | first =>
    iexfalso
    simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    icases Hbody with ⟨%bl, %jd, %cd, %ms, %n, %Dd, %b, -, Hf, -⟩
    iapply dataBorn_fresh c.γf _ b $$ [Hf]
    iframe Hb Hf
  | opened =>
    iexfalso
    simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    icases Hbody with ⟨%bl, %jd, %cd, %ms, %n, %Dd, %i0, %Dl, %Dc, %b, %x, -, Hf, -⟩
    iapply dataBorn_fresh c.γf _ b $$ [Hf]
    iframe Hb Hf
  | moved =>
    iexfalso
    simp only [Perennial.EtcdGrove.Robust.dataBodyAt]
    icases Hbody with ⟨%bl, %jd, %cd, %ms, %n, %Dd, %J, %i0, %Dl, %Dc, %b, %x, -, Hf, -⟩
    iapply dataBorn_fresh c.γf _ b $$ [Hf]
    iframe Hb Hf
  | run o => iframe Hbody; ipureintro; simp
  | ropen γo => iframe Hbody; ipureintro; simp
  | ren j => iframe Hbody; ipureintro; simp

/-- `walRestartHist` of the empty history. -/
theorem walRestartHist_nil : walRestartHist ([] : WalHist) = [] := by
  simp [walRestartHist, walNeedsDrop, walNeedsDropFrom]

/-- **The WAL store's closed arm is born**: at a not-born state (`w.fresh? = some k`) it is `False` (its mark is the
read history's length, and a not-born state with a `Save` has mark `0`, so the history is empty and reads nothing). -/
theorem walClosedK_unborn (a : WalA GF) (iw : Nat) (Hs : WalHist) (dr : Bool) (ic : w64 × w64) (w : WalAbs)
    (k : WalFresh) (hk : w.fresh? = some k) :
    Perennial.EtcdGrove.Robust.walClosedK a iw Hs dr ic w ⊢ False := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [Perennial.EtcdGrove.Robust.walClosedK]; iintro H; iexact H
  · simp only [Perennial.EtcdGrove.Robust.walClosedK]; iintro H; iexact H
  · cases m with
    | succ m => simp [WalAbs.fresh?] at hk
    | zero =>
      simp only [Perennial.EtcdGrove.Robust.walClosedK]
      iintro ⟨%d, %σ, -, -, -, -, %hf⟩
      obtain ⟨-, -, -, -, hm, hc⟩ := hf
      have e : Hs = [] := List.eq_nil_of_length_eq_zero hm.symm
      subst e
      exfalso
      cases dr <;> simp [walRestartHist_nil, Perennial.EtcdGrove.Robust.walReadsOf] at hc

/-- **A lent WAL's crash with the history from the code** (slot arm (ii)'s open WAL, before `newRaftNode`): the lent
residue `walRep_crash` leaves, the history `walHistH h Hs true` the code holds and its synced mark `m0`, with the crash
facts of every prefix from `m0` on (`walOkFrom m0 Hs`), give the next generation's `walBornC` at a kept prefix
`Hs.take j`, `m0 ≤ j`, which reads some `σ` (`walRepR_born_crash` fed directly). -/
theorem compCrash_walLentCode (h : WalH GF) (W' : WalFs.WalGS GF) (md : WalMeta) (m m0 : Nat) (Hs : WalHist)
    (hok : Perennial.EtcdGrove.Robust.walOkFrom m0 Hs) (E : CoPset) :
    letI := h.ext; letI := h.semOk; letI := h.has;
    ⊢ WalFs.walCrashWal h.W W' -∗ Perennial.EtcdGrove.Robust.walLentAt h md m -∗ WalFs.walUnlockedTok (W := W') -∗
      Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half -∗ walHistH h Hs true -∗
      (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc m0) ={E}=∗
      ∃ (j : Nat) (σ : StorContents), ⌜m0 ≤ j ∧ j ≤ Hs.length ∧ walRead (Hs.take j) = some σ⌝ ∗
        Perennial.EtcdGrove.Robust.walBornC h W' md m (Hs.take j) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  iintro Hcs Hl Hu Hc HH #Hm
  ihave Hb := Perennial.EtcdGrove.Robust.walRepR_born_crash h W' md m E $$ [Hcs Hl Hu Hc]
  · iframe Hcs Hl Hu Hc
  imod Hb $$ %Hs %m0 HH Hm with ⟨-, %j, %hj, Hf⟩
  obtain ⟨hs, h1, h2, h3⟩ := hok j hj.1 hj.2
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 hs
  imodintro
  iexists j, σ
  isplitr
  · ipureintro; exact ⟨hj.1, hj.2, hσ⟩
  have hpre : walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧ walCommitMono (Hs.take j) ∧
      walIdxLe (2 ^ 61 - 1) (Hs.take j) := ⟨hσ, h1, h2, h3⟩
  iapply Hf $$ %σ %hpre

/-- **The WAL store's open arm at a born state** (the run's handle `h` shot, arms (i)/(ii)): the history lent to raft
(`walLentAt`), or the files held by the store (`walFilesK`, the closed form under an open handle), which raft's
durability invariant refutes at the crash (`compCrash_filesK_dur`). -/
theorem compCrash_walBornArm (a : WalA GF) (γk γhw : GName) (h : WalH GF) (ha : h.toWalA = a) (md : WalMeta)
    (c : StorContents) (H : List StorContents) (m : Nat) :
    Perennial.EtcdGrove.Robust.walHdlS γhw h ∗ walRepR a γk γhw (.made md (c :: H) m) ⊢
      Perennial.EtcdGrove.Robust.walLentAt h md m ∨
      (∃ (i : Nat) (σ : StorContents) (id cid : w64) (Hs : WalHist),
        walFilesK h.toWalA id cid i σ Hs false) := by
  iintro ⟨#Hs, Hr⟩
  iunfold walRepR at Hr
  icases Hr with (⟨%iw, %Hs', %dr, %ic, -, -, Hp⟩ | ⟨%h', #Hs', %ha', Hrep⟩ | Hf)
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walHdl_PS γhw h
    isplitl [Hp]
    · iexact Hp
    · iexact Hs
  rotate_left
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walFreshK_shot a γk γhw _ h
    isplitr
    · iexact Hs
    · iexact Hf
  · ihave %he := Perennial.EtcdGrove.Robust.walHdl_SS γhw h h' (ha.trans ha'.symm) $$ [Hs Hs']
    · isplitr
      · iexact Hs
      · iexact Hs'
    subst he
    simp only [walRep]
    icases Hrep with (Hl | ⟨%i, %σ, %id, %cid, %Hs2, Hf, -⟩)
    · ileft; iexact Hl
    · iright; iexists i, σ, id, cid, Hs2; iexact Hf

/-- **A store holding the files of the WAL raft holds open is refuted at the crash**: raft's crash law
(`rnDurK_crash.law`) hands its callback the history `walHistH h`, whose WAL fragment excludes the store's
(`walHistH_dirIsI_excl`); its stop's arm is refuted by the stop's token (`rnTakenK_stop`). -/
theorem compCrash_filesK_dur (hR : rnDurK_crash.law (GF := GF)) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (h : WalH GF) (E : CoPset) (hE1 : ↑rnDurKN ⊆ E) (hE2 : ↑srvClusterN ⊆ E \ ↑rnDurKN)
    (i : Nat) (σ : StorContents) (id' cid : w64) (Hs : WalHist) :
    letI := srvStor (GF := GF) γn
    (⊢ srvDurKeep γn id νk h -∗ isCluster γn.cl srvClusterN -∗ £ 1 -∗ crashed -∗
      walFilesK h.toWalA id' cid i σ Hs false ={E}=∗ False) := by
  iintro Hk #Hcl Hlc #Hcr Hf
  iunfold srvDurKeep at Hk
  icases Hk with ⟨#Hinv, Htk, Hx, Hst⟩
  imod hR γn id νk h E (fun _ _ => iprop(False)) hE1 hE2 $$ Hinv Hcl Hlc Hcr Htk Hx [Hf] with
    (⟨%S, %σ', %l, %Hc, HF, -⟩ | Ht)
  · iintro %Hs' %n Hr -
    iexfalso
    iunfold walFilesK at Hf
    icases Hf with ⟨%d, Hd, -⟩
    iunfold WalFs.walDiskAtI at Hd
    iapply walHistH_dirIsI_excl h Hs' true h.dir i (some d) $$ Hr Hd
  · iexact HF
  · imod memberCrash.rnTakenK_stop γn id νk h E hE1 $$ Hinv Ht Hst with %hF
    exact hF.elim

/-- `P ⊢ □ Q` keeps `P`: `P ⊢ P ∗ □ Q` (how a persistent consequence of an exclusive row is read without spending it,
`compKBRows.law` on the carried `KBc D D`). -/
theorem sep_keep_pers {P Q : IProp GF} (h : P ⊢ □ Q) : P ⊢ P ∗ □ Q :=
  (and_intro .rfl h).trans (@persistent_and_sep_mp _ _ _ _ Iris.Std.TCOr.r)

/-- **The born WAL and raft's durable state across a crash, from slot arm (i)** (`walRepR_born_rnDurK` keeping
`rnDurK_crash.law`'s post): raft's durability keep `srvDurKeep` (the invariant, its crash tokens and the stop's token,
which refutes the stop's arm `rnTakenK`, `rnTakenK_stop`) and the lent residue `compCrash_walOpen` gives (the crash view
at the new names `W'`) give the next generation's `walBornC` at a kept prefix `Hc` reading `σ`, raft's durable state
`S` that `σ` holds, the id's vacancy, and the crash image's certificates (`walSnapCert`, the committed log's lower
bound `l`: `crashImageR_of_rnDurK`'s inputs). -/
theorem compCrash_bornDur (hR : rnDurK_crash.law (GF := GF)) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (h : WalH GF) (W' : WalFs.WalGS GF) (md : WalMeta) (m : Nat) (E : CoPset)
    (hE1 : ↑rnDurKN ⊆ E) (hE2 : ↑srvClusterN ⊆ E \ ↑rnDurKN) :
    letI := srvStor (GF := GF) γn
    (⊢ srvDurKeep γn id νk h -∗ isCluster γn.cl srvClusterN -∗ £ 1 -∗ crashed -∗
      (letI := h.ext; letI := h.semOk; letI := h.has
        iprop(WalFs.walCrashWal h.W W' ∗ Perennial.EtcdGrove.Robust.walLentAt h md m ∗ WalFs.walUnlockedTok (W := W') ∗
          Fs.osCallPerm (Fs.callKey h.R h.dir) (1 : Qp).half)) ={E}=∗
      ∃ (S : RaftState) (σ : StorContents) (l : List LogEntry) (Hc : WalHist),
        Perennial.EtcdGrove.Robust.walBornC h W' md m Hc ∗
        ⌜walRead Hc = some σ ∧ StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ⌝ ∗
        raftState γn.cl id S ∗ nodeVacant γn.cl id ∗ walSnapCert γn.cl σ ∗ isCommittedLogLb γn.cl l) := by
  iintro Hk #Hcl Hlc #Hcr Hw
  iunfold srvDurKeep at Hk
  icases Hk with ⟨#Hinv, Htk, Hx, Hst⟩
  ihave Hcb := Perennial.EtcdGrove.Robust.walRepR_born_crash h W' md m (E \ ↑rnDurKN) $$ Hw
  imod hR γn id νk h E (fun Hc _ => Perennial.EtcdGrove.Robust.walBornC h W' md m Hc) hE1 hE2 $$
      Hinv Hcl Hlc Hcr Htk Hx Hcb with
    (⟨%S, %σ, %l, %Hc, HΦ, HrS, Hvac, %hp, #Hsc, -, -, #Hl⟩ | Ht)
  · imodintro
    iexists S, σ, l, Hc
    iframe HΦ HrS Hvac Hsc Hl
    ipureintro; exact ⟨hp.2.2.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  · imod memberCrash.rnTakenK_stop γn id νk h E hE1 $$ Hinv Ht Hst with %hF
    exact hF.elim

end small

section gen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`compCrash_bornDur` across two generations**: raft's keep and crash at the crashed generation `L`, the lent
residue (with the WAL directory's call permission's half) and the next generation's `walBornC` at `L'` (the history
`walHistH` is the same at both, `walHistH_gen`; the crash view, the lock token and the synced mark name no
generation). -/
theorem compCrash_bornDurG (L L' : GooseLocalGS GF) (hR : rnDurK_crash.law (GF := GF) (hG := ⟨G, atCtx L⟩))
    (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) (W' : WalFs.WalGS GF) (md : WalMeta) (m : Nat)
    (E : CoPset) (hE1 : ↑rnDurKN ⊆ E) (hE2 : ↑srvClusterN ⊆ E \ ↑rnDurKN) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    letI := srvStor (GF := GF) γn
    (⊢ srvDurKeep (hG := ⟨G, atCtx L⟩) γn id νk h -∗ isCluster (GF := GF) γn.cl srvClusterN -∗ £ 1 -∗
      crashed (hC := (atCtx L).goose_crashGS) -∗
      (letI := h.ext; letI := h.semOk; letI := h.has
        iprop(WalFs.walCrashWal h.W W' ∗ Perennial.EtcdGrove.Robust.walLentAt h md m ∗ WalFs.walUnlockedTok (W := W') ∗
          Fs.osCallPerm (L := atCtx L') (Fs.callKey h.R h.dir) (1 : Qp).half)) ={E}=∗
      ∃ (S : RaftState) (σ : StorContents) (l : List LogEntry) (Hc : WalHist),
        Perennial.EtcdGrove.Robust.walBornC (hG := ⟨G, atCtx L'⟩) h W' md m Hc ∗
        ⌜walRead Hc = some σ ∧ StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ⌝ ∗
        raftState (GF := GF) γn.cl id S ∗ nodeVacant (GF := GF) γn.cl id ∗
        walSnapCert (hG := ⟨G, atCtx L⟩) γn.cl σ ∗ isCommittedLogLb (GF := GF) γn.cl l) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro Hk #Hcl Hlc #Hcr Hw
  iunfold srvDurKeep at Hk
  icases Hk with ⟨#Hinv, Htk, Hx, Hst⟩
  ihave Hcb := Perennial.EtcdGrove.Robust.walRepR_born_crash (hG := ⟨G, atCtx L'⟩) h W' md m (E \ ↑rnDurKN) $$ Hw
  imod hR γn id νk h E (fun Hc _ => Perennial.EtcdGrove.Robust.walBornC (hG := ⟨G, atCtx L'⟩) h W' md m Hc)
      hE1 hE2 $$ Hinv Hcl Hlc Hcr Htk Hx [Hcb] with
    (⟨%S, %σ, %l, %Hc, HΦ, HrS, Hvac, %hp, #Hsc, -, -, #Hl⟩ | Ht)
  · iintro %Hs %n Hr #Hsy
    ihave Hr := (walHistH_gen (G := G) L L' h Hs true).1 $$ Hr
    imod Hcb $$ %Hs %n Hr Hsy with ⟨Hr, %j, %hj, Hf⟩
    ihave Hr := (walHistH_gen (G := G) L L' h Hs true).2 $$ Hr
    imodintro
    iframe Hr
    iexists j
    isplitr
    · ipureintro; exact hj
    iintro %σ' %hr
    iapply Hf $$ %σ' %hr
  · imodintro
    iexists S, σ, l, Hc
    iframe HΦ HrS Hvac Hsc Hl
    ipureintro; exact ⟨hp.2.2.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  · imod memberCrash.rnTakenK_stop (hG := ⟨G, atCtx L⟩) γn id νk h E hE1 $$ Hinv Ht Hst with %hF
    exact hF.elim

end gen

end Robust
end etcd_dist
end EtcdGrove
end Perennial
