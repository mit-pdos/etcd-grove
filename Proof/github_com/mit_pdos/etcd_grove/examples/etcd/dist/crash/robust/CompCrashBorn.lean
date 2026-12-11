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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompCrashClosed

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
    icases Hbody with (⟨%bl, %jd, %cd, %ms, %n, %Dd, %b, -, Hf, -⟩ | HL)
    · iapply dataBorn_fresh c.γf _ b $$ [Hf]
      iframe Hb Hf
    · icases Perennial.EtcdGrove.Robust.dataFirstLeft_fresh c cl g d $$ HL with ⟨%b, Hf, -⟩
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
  | ropen γo n => iframe Hbody; ipureintro; simp
  | ren j => iframe Hbody; ipureintro; simp
  | live j dur m => iframe Hbody; ipureintro; simp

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
theorem compCrash_walBornArm (a : WalA GF) (γk γhw γhw2 γnm γds : GName) (h : WalH GF) (ha : h.toWalA = a) (md : WalMeta)
    (c : StorContents) (H : List StorContents) (m : Nat) :
    Perennial.EtcdGrove.Robust.walHdlCur γhw γhw2 h ∗ walRepR a γk γhw γhw2 γnm γds (.made md (c :: H) m) ⊢
      Perennial.EtcdGrove.Robust.walLentAt h md m ∨
      (∃ (i : Nat) (σ : StorContents) (id cid : w64) (Hs : WalHist),
        walFilesK h.toWalA id cid i σ Hs false) := by
  iintro ⟨Hcur, Hr⟩
  iunfold walRepR at Hr
  icases Hr with (⟨%iw, %Hs', %dr, %ic, -, -, Hp, -⟩ | ⟨%h', Hcur', %ha', Hrep⟩ | ⟨Hf, -⟩)
  · iexfalso
    iapply Perennial.EtcdGrove.Robust.walHdlCur_Q γhw γhw2 h $$ [Hp Hcur]
    iframe Hp Hcur
  rotate_left
  · iexfalso
    iunfold Perennial.EtcdGrove.Robust.walHdlCur at Hcur
    icases Hcur with (⟨#Hs, -⟩ | ⟨%h0, #Hs, -⟩)
    · iapply Perennial.EtcdGrove.Robust.walFreshK_shot a γk γhw γnm γds _ h $$ [Hs Hf]; iframe Hs Hf
    · iapply Perennial.EtcdGrove.Robust.walFreshK_shot a γk γhw γnm γds _ h0 $$ [Hs Hf]; iframe Hs Hf
  · ihave %he := Perennial.EtcdGrove.Robust.walHdlCur_SS γhw γhw2 h h' (ha.trans ha'.symm) $$ [Hcur Hcur']
    · iframe Hcur Hcur'
    subst he
    ihave Hrep := Perennial.EtcdGrove.Robust.walRepK_rep γk γhw2 h _ $$ Hrep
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
  · iintro %Hs' %n %_ Hr -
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
  ihave Hcb := rnDurK_cb_lift (fun Hs n => n = 0 → snapLone Hs) _ $$ Hcb
  imod hR γn id νk h E (fun Hc _ => Perennial.EtcdGrove.Robust.walBornC h W' md m Hc) hE1 hE2 $$
      Hinv Hcl Hlc Hcr Htk Hx Hcb with
    (⟨%S, %σ, %l, %Hc, HΦ, HrS, Hvac, %hp, #Hsc, -, -, #Hl, -⟩ | Ht)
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
        walSnapCert (hG := ⟨G, atCtx L⟩) γn.cl σ ∗ isCommittedLogLb (GF := GF) γn.cl l ∗
        -- (#92 n4b, route (c)) the kept prefix's dangling snapshot records valid (raft's crash law's row)
        walDanglingValid (hG := ⟨G, atCtx L⟩) γn.cl (γn.snapLoc id) Hc ∗
        -- (boot1p (1′)) at a boot voter, a kept prefix holding a `Save` reads past the bootstrap log
        ⌜id ∈ γn.cl.bootVoters → walHasSave Hc → γn.cl.bootLen ≤ σ.commit⌝) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iintro Hk #Hcl Hlc #Hcr Hw
  iunfold srvDurKeep at Hk
  icases Hk with ⟨#Hinv, Htk, Hx, Hst⟩
  ihave Hcb := Perennial.EtcdGrove.Robust.walRepR_born_crash (hG := ⟨G, atCtx L'⟩) h W' md m (E \ ↑rnDurKN) $$ Hw
  imod hR γn id νk h E (fun Hc _ => Perennial.EtcdGrove.Robust.walBornC (hG := ⟨G, atCtx L'⟩) h W' md m Hc)
      hE1 hE2 $$ Hinv Hcl Hlc Hcr Htk Hx [Hcb] with
    (⟨%S, %σ, %l, %Hc, HΦ, HrS, Hvac, %hp, #Hsc, -, #Hdg, #Hl, %hbs⟩ | Ht)
  · iintro %Hs %n %_ Hr #Hsy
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
    iframe HΦ HrS Hvac Hsc Hl Hdg
    isplitr
    · ipureintro; exact ⟨hp.2.2.2.2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
    ipureintro; exact hbs
  · imod memberCrash.rnTakenK_stop (hG := ⟨G, atCtx L⟩) γn id νk h E hE1 $$ Hinv Ht Hst with %hF
    exact hF.elim

end gen

section born
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt] [Hi : HasExt idIssueExt]
variable [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **A born carry's rows** (`hKB`, `compKBRows.law`'s instance): the carried payload's `KBc D D` holds the image's data
rows `compRestD` at the old generation, the carry kept. -/
theorem dataCarry_bornRows (C : MemberCl) (id : w64) (L L' : GooseLocalGS GF) (c : Perennial.EtcdGrove.Robust.DataN)
    (cl : Perennial.EtcdGrove.Robust.DataCl GF) (d' : DataAbs)
    (hKB : ∀ Dl Dc : backend.Data, cl.KBc0 Dl Dc ⊢ □ (∃ γm : GName, compRestD (hG := ⟨G, atCtx L⟩) C id γm Dc)) :
    Perennial.EtcdGrove.Robust.dataCarry L' c cl true d' ⊢
      Perennial.EtcdGrove.Robust.dataCarry L' c cl true d' ∗
      ∃ D : backend.Data, ⌜d'.db = some D⌝ ∗ □ (∃ γm : GName, compRestD (hG := ⟨G, atCtx L⟩) C id γm D) := by
  unfold Perennial.EtcdGrove.Robust.dataCarry
  simp only [↓reduceIte]
  iintro ⟨⟨#Hb, %D, %hD, Hkb⟩, Hx⟩
  icases sep_keep_pers (hG := ⟨G, atCtx L⟩) (hKB D D) $$ Hkb with ⟨Hkb, #Hr⟩
  isplitl [Hkb Hx]
  · isplitl [Hkb]
    · isplitr; · iexact Hb
      iexists D; isplitr; · ipureintro; exact hD
      iexact Hkb
    iexact Hx
  · iexists D; isplitr; · ipureintro; exact hD.1
    iexact Hr

/-- **`I_comp_crash`'s born case at slot arm (i)** (plan (B), B-i): the keep opened at a born member (`compCrash_open`,
`compCrash_life`'s born arm: the store's `w` born, `walSaved`, `dataBorn`), the run's keep slot at arm (i) (raft's
durability keep, the WAL's keep, the handle shot at `h`), the crash, the next generation's `osInv`, the crash rest and
the id issuer's crash start give the next generation's disk at an image `ws` and its protocol state. The file system's
crash and the data body's (`compCrash_data`; the body past the move, `dataBodyAt_bornPh`), the WAL's born open arm
(`compCrash_walBornArm`: the files arm refuted by raft, `compCrash_filesK_dur`; the lent arm crashed with raft's
durability, `compCrash_bornDurG`), the data rows from the carried payload (`hKB`) and the WAL's crash image
(`compRestI_crash`), the area's invariants at the new names (`walAreaInv_of_ok`, the root's durability carried,
`dirDurable_crash_keep`). `hKB` and `hWA` are `compKBRows.law`'s and `compWalA_crash.law`'s instances. -/
theorem compCrash_born (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (L L' : GooseLocalGS GF) (hR : rnDurK_crash.law (GF := GF) (hG := ⟨G, atCtx L⟩))
    (hKB : ∀ (γ : GName) (Dl Dc : backend.Data), P.cl.KBc γ Dl Dc ⊢ □ (∃ γm : GName, compRestD (hG := ⟨G, atCtx L⟩) C id γm Dc))
    (hWA : ∀ (a : WalA GF) (W' : WalFs.WalGS GF), P.walA L a → W'.roots = a.R → P.walA L' { a with W := W' })
    (hE2 : ↑srvClusterN ⊆ (⊤ : CoPset) \ ↑rnDurKN)
    (Q : Fs.OsState → Fs.OsState → Prop) (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st') (V' : Fs.Hist)
    (hfs : ∃ cx, backend.theFs GF = some cx)
    (hrb : ReceiptBoundLe GF (2 ^ 62)) (henc : ∀ hs, (walSrvMr.encState hs).length < 2 ^ 32)
    (N : CompN) (n : CompRN GF) (γn : SrvRaft) (νk : WalNamesK GF) (h : WalH GF) (w : WalAbs) (md : List w8)
    (d : DataAbs) (ph : DataPh)
    (hN : N.c.dd = cfg.DataDir' ∧ P.walA L n.a ∧ N.c.R = n.a.R ∧ compGeo N.c n.a)
    (hsl : C.γ.snapLoc id = some N.c.γd) (hγ : γn.cl = C.γ.cl) (hγs : γn.snapLoc id = C.γ.snapLoc id)
    (ha : h.toWalA = n.a) (hb : w.born) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    ⊢ memberCrash.memberClusterFacts (hG := ⟨G, atCtx L⟩) C -∗ crashed (hC := (atCtx L).goose_crashGS) -∗
      Fs.osInv (L := atCtx L') -∗
      Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := atCtx L)) (gooseIdIssueGS (L := atCtx L')) -∗ £ 4 -∗
      walRepR (hG := ⟨G, atCtx L⟩) n.a n.γk n.γhw n.γhw2 n.γnm n.γds w -∗ walSaved (GF := GF) N.γwf md -∗
      dataBorn (GF := GF) N.c.γf -∗ Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) n.a -∗
      Perennial.EtcdGrove.Robust.dataBodyAt (hG := ⟨G, atCtx L⟩) N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf)) n.g d ph -∗
      Perennial.EtcdGrove.Robust.dataH (hG := ⟨G, atCtx L⟩) N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf)) n.g -∗
      Perennial.EtcdGrove.Robust.dataUnbornIn (hG := ⟨G, atCtx L⟩) N.c n.g ph -∗
      Perennial.EtcdGrove.Robust.walHdlCur (hG := ⟨G, atCtx L⟩) n.γhw n.γhw2 h -∗
      srvDurKeep (hG := ⟨G, atCtx L⟩) γn id νk h -∗ srvWalKeep (hG := ⟨G, atCtx L⟩) h ={⊤}=∗
      ∃ (γm' : GName) (ws : Perennial.EtcdGrove.Robust.DiskImage), compDiskI C cfg id P γm' L' ws ∗
        slotProtoI (hG := ⟨G, atCtx L'⟩) C id γm' ws.S := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  obtain ⟨hdd, hwa, hR', hgeo⟩ := hN
  rw [← ha] at hwa hR' hgeo
  obtain ⟨hne, hr, hia, hcl, hfit, hpa⟩ := hgeo
  have hext : h.ext = Sf := (Hf.sem_eq.symm.trans h.has.sem_eq).symm
  have hsd : config.snapDirOf N.c.dd = joinPath N.c.dd [go!"member", go!"snap"] := by
    rw [config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl)]
    simp [Fs.child, joinPath, List.append_assoc]
  iintro #Hcf #Hcr #Hos Hrest Hic Hlc Hwr #Hsv #Hborn #Hai Hbody #HH Hun Hhs Hdk Hwk
  -- the cluster
  ihave #Hcl : isCluster C.γ.cl srvClusterN $$ []
  · iunfold memberCrash.memberClusterFacts at Hcf
    iunfold etcdstart.clusterFacts at Hcf
    icases Hcf with ⟨#Hsrl, -⟩
    iunfold srvRaftLogInv at Hsrl
    icases Hsrl with ⟨-, Hok, -⟩
    iunfold srvClusterOk at Hok
    icases Hok with ⟨Hc, -⟩
    iexact Hc
  -- the data body is past the move
  icases dataBodyAt_bornPh (GF := GF) N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf)) n.g d ph $$ Hborn Hbody with ⟨%hph, Hbody⟩
  icases (lc_split (n := 3) (m := 1)).1 $$ Hlc with ⟨Hl3, Hl1⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ Hl3 with ⟨Hc1, Hl2⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hl2 with ⟨Hc2, Hc3⟩
  -- the file system's crash and the data body's
  imod compCrash_data L L' h hext Q hQ hA1 V' N.c (P.cl.atK N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf)) n.g d ph ⟨hph.1, hph.2.1⟩ hR' hne hr hia hsd hfit hfs hrb henc
      $$ Hwk Hcr Hos Hrest Hc1 Hc2 Hc3 HH Hbody Hun
    with ⟨%W', %d', %born, %D2, ⟨%hWR, Hcw, Hu, Hcp, Hct, #Hok⟩, %hdc, -, Hidle, Hcar, -⟩
  ihave Hcar := (dataCarry_atK P.cl N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf) L' N.c born d').1 $$ Hcar
  ihave Hidle := (dataIdle_atK P.cl N.γkb (P.cl.keyOf C.γ n.ρo n.γq n.γpf) L' N.c born d').1 $$ Hidle
  -- the born outcome
  cases born with
  | false =>
    iexfalso
    iunfold Perennial.EtcdGrove.Robust.dataCarry at Hcar
    isimp only [Bool.false_eq_true, ↓reduceIte] at Hcar
    icases Hcar with ⟨⟨⟨%b0, Hf0, -⟩, -⟩, -⟩
    have hbn : dataBorn (GF := GF) (hG := ⟨G, atCtx L⟩) N.c.γf ⊢
        dataBorn (GF := GF) (hG := ⟨G, Perennial.EtcdGrove.Robust.atCtxD L'⟩) N.c.γf := by
      unfold dataBorn; exact .rfl
    ihave Hborn' := hbn $$ Hborn
    iapply dataBorn_fresh (GF := GF) (hG := ⟨G, Perennial.EtcdGrove.Robust.atCtxD L'⟩) N.c.γf _ b0
    isplitr [Hf0]
    · iexact Hborn'
    · iexact Hf0
  | true =>
  letI := h.ext; letI := h.semOk; letI := h.has
  -- the born WAL's shape
  obtain ⟨wm, c0, H0, m0, rfl⟩ : ∃ wm c0 H0 m0, w = WalAbs.made wm (c0 :: H0) (m0 + 1) := by
    rcases w with _ | ⟨wm, _ | ⟨c0, H0⟩, _ | m0⟩
    all_goals first | exact ⟨_, _, _, _, rfl⟩ | (simp [WalAbs.born] at hb)
  -- the area root's durability across the crash
  have hai : Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) n.a ⊢
      Perennial.EtcdGrove.Robust.walAreaInv (hG := ⟨G, atCtx L⟩) h.toWalA := by rw [ha]
  ihave #Hai' := hai $$ Hai
  iunfold Perennial.EtcdGrove.Robust.walAreaInv at Hai'
  icases Hai' with ⟨-, -, #Hdd⟩
  icases WalFs.dirDurable_crash_keep (W := h.W) (W' := W') h.r $$ Hcw Hdd with ⟨Hcw, #Hdd'⟩
  -- the WAL store's born open arm
  icases compCrash_walBornArm n.a n.γk n.γhw n.γhw2 n.γnm n.γds h ha wm c0 H0 (m0 + 1) $$ [Hhs Hwr] with (Hl | ⟨%i, %σ0, %id0, %cid, %Hs0, Hfk⟩)
  · isplitl [Hhs]; · iexact Hhs
    iexact Hwr
  rotate_left
  · imod compCrash_filesK_dur hR γn id νk h ⊤ (by simp) hE2 i σ0 id0 cid Hs0 $$ Hdk [] Hl1 Hcr Hfk with %hF
    · rw [hγ]; iexact Hcl
    exact hF.elim
  -- raft's durability crashed with the lent history
  icases (Fs.osCallPerm_halves (L := atCtx L') (Fs.callKey h.R h.dir) 1).1 $$ Hcp with ⟨Hcp1, -⟩
  imod compCrash_bornDurG L L' hR γn id νk h W' wm (m0 + 1) ⊤ (by simp) hE2 $$ Hdk [] Hl1 Hcr [Hcw Hl Hu Hcp1]
    with ⟨%S, %σ, %l, %Hc, Hbc, %hpure, Hrs, Hnv, #Hsc, #Hlb, #Hdg, %hbs⟩
  · rw [hγ]; iexact Hcl
  · iframe Hcw Hl Hu Hcp1
  obtain ⟨hrd, hS⟩ := hpure
  iunfold Perennial.EtcdGrove.Robust.walBornC at Hbc
  icases Hbc with ⟨Hrc, %hm, -⟩
  have hne' : Hc ≠ [] := by intro e; subst e; simp at hm
  -- (#92 n4b, route (c)) raft's row at the kept prefix, at the member's names (T5: arm (i)'s snapshot location), into
  -- the WAL at rest at its history
  ihave #Hdg' : walDanglingValid (hG := ⟨G, atCtx L'⟩) C.γ.cl (C.γ.snapLoc id) Hc $$ []
  · have hdg : walDanglingValid (hG := ⟨G, atCtx L⟩) γn.cl (γn.snapLoc id) Hc ⊢
        walDanglingValid (hG := ⟨G, atCtx L'⟩) C.γ.cl (C.γ.snapLoc id) Hc := by
      rw [hγ, hγs]; exact .rfl
    iapply hdg $$ Hdg
  ihave Hrc := Perennial.EtcdGrove.Robust.walRepCD_tag (hG := ⟨G, atCtx L'⟩) { h.toWalA with W := W' }
    (walDanglingValid (hG := ⟨G, atCtx L'⟩) C.γ.cl (C.γ.snapLoc id)) Hc _ $$ [Hrc Hdg']
  · iframe Hrc Hdg'
  -- the data rows of the carried payload
  icases dataCarry_bornRows C id L L' N.c (P.cl.at N.γkb) d' (hKB N.γkb) $$ Hcar with ⟨Hcar, %D, %hD, #HrD⟩
  icases HrD with ⟨%γm, HrD⟩
  -- (boot1p (1′), T8) the kept prefix holds a `Save`: SCRATCH placeholder for T8's save witness in `walLentAt`
  have hsave : walHasSave Hc := by sorry
  have hbt : id ∈ C.γ.cl.bootVoters → C.γ.cl.bootLen ≤ σ.commit := by
    rw [← hγ]; exact fun hv => hbs hv hsave
  imod compRestI_crash C id L L' γm D S σ l hS hbt $$ HrD Hic [Hsc] [Hlb] with ⟨%γm', Hri, Hreg⟩
  · rw [← hγ]; iexact Hsc
  · rw [← hγ]; iexact Hlb
  have hbn : dataBorn (GF := GF) (hG := ⟨G, atCtx L⟩) N.c.γf ⊢ dataBorn (GF := GF) (hG := ⟨G, atCtx L'⟩) N.c.γf := by
    unfold dataBorn; exact .rfl
  have hsv : walSaved (GF := GF) N.γwf md ⊢ walSaved (GF := GF) N.γwf md := by
    unfold walSaved; exact .rfl
  ihave #Hborn' := hbn $$ Hborn
  ihave #Hsv' := hsv $$ Hsv
  imodintro
  iexists γm', ⟨σ, D, S⟩
  isplitl [Hrc Hct Hidle Hcar Hri]
  · iunfold compDiskI
    iexists N, { h.toWalA with W := W' }, Perennial.EtcdGrove.Robust.walAbsOfHist wm Hc Hc.length, d', md
    isplitr
    · ipureintro
      exact ⟨hdd, hWA _ W' hwa hWR, hR', ⟨hne, hr, hia, hcl, hfit, hpa⟩,
        Perennial.EtcdGrove.Robust.absOf_walAbsOfHist S wm Hc.length hne' hrd hD, hsl⟩
    isplitl [Hrc]; · iexact Hrc
    isplitl [Hct]; · iexact Hct
    isplitr
    · iapply walAreaInv_of_ok L' { h.toWalA with W := W' }
      iframe Hok Hdd'
    isplitl [Hidle]; · iexact Hidle
    isplitl [Hcar]; · iexact Hcar
    isplitr; · iexact Hsv'
    isplitr; · iexact Hborn'
    iexact Hri
  · iunfold slotProtoI
    rw [← hγ]
    iframe Hrs Hnv Hreg

end born

end Robust
end etcd_dist
end EtcdGrove
end Perennial
