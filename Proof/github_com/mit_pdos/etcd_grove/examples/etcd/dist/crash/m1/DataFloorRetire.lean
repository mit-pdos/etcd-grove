/- Lean-first (no Rocq counterpart).

**The crash-to-open transfer of the floor's certificates** (I-S; WAL lead 27, 2026-12-13; codex-1 #92 7677273781,
ledger "The crash-to-open floor transfer"). A snapshot record's certificate `srvSnapSd γsd γf x` names the floor `γf`
of the generation that wrote it: the floor's lower bound, or the receipt map's fragment beside the saved `.snap.db`.
Each open allocates a fresh floor (`dataOpenB_pin`), and until now the crash consumed the old floor's authority and
receipt map (`dataStoreB_crashCore`), so nothing related an old certificate to the next generation's data.

* `floorRet γf d`: the old floor retired at the crash: its authority and its receipt map frozen (each in an
  invariant at a fixed value), with the pure facts that every index at most the floor and every recorded receipt is
  `openOk` of the data `d` the crash leaves (`openOk`: index 0, at most the held backend's stored index, or a held
  received image: the form `dataOpenB_pin`'s `hA` re-certifies at the new floor).
* `floorRet_freeze`: the producer at the crash, from the authority, the receipt map and their pure facts.
* `floorRet_freezeAt`: the same from the store's own rows, at any crash arm.
* `floorRet_open`: the consumer at the next open: an old certificate is `openOkW` of the opened data.
* (WAL lead 55, codex-1 #92 7679200531) the positive-WAL evidence `pw` (`walSyncedIn (walOf w)` of the WAL beside the
  data): the arms freeze with `0 < f → pw` (lead 53's floor-row producer), a removal's receipt gives it (`rmLiveB_pw`),
  the running arm drops an image only beside it (`openOkW_dropped`), and it crosses a later crash (`floorRet_crash`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornStage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataFloorDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std backend

section pure
variable [GooseExts]

/-- (I-W; WAL lead 55) **At rest a WAL with a record is synced**: the rest form's mark is its history's length
(`walRestRep_rest`, `walAbsCrash_rest`), so a record is a synced record (`walReadsOf`: one entry per writing operation). -/
theorem walSyncedIn_of_rest {w : Perennial.EtcdGrove.Robust.WalAbs} (hr : w.rest) (hn : ¬ noRecord w) :
    walSyncedIn (walOf w) := by
  rcases w with _ | ⟨md, H, m⟩
  · exact absurd rfl hn
  · simp only [Perennial.EtcdGrove.Robust.WalAbs.rest] at hr
    unfold noRecord at hn
    simp only [walOf_made, Skel.Model.hist, List.map_eq_nil_iff] at hn
    refine ⟨md, H.map rsOf, m, rfl, ?_, by simp [hr]⟩
    rcases H with _ | ⟨x, H⟩
    · exact absurd rfl hn
    · simp at hr; omega

/-- (I-S; WAL lead 40) **`openOk` reads only the data's backend and snaps**: the same at any `d'` agreeing on them
(the `{… with prov := none}` successors of the crash cores, and a rest crash before the next open). -/
theorem openOk_congr {d d' : DA} (hdb : d'.db = d.db) (hs : d'.snaps = d.snaps) (j : Nat) :
    openOk d j → openOk d' j := by
  unfold openOk; rw [hdb, hs]; exact id

theorem openOkW_congr {d d' : DA} (hdb : d'.db = d.db) (hs : d'.snaps = d.snaps) (pw : Prop) (j : Nat) :
    openOkW d pw j → openOkW d' pw j :=
  fun ⟨ho, hn⟩ => ⟨openOk_congr hdb hs j ho, by rw [hs]; exact hn⟩

end pure

section retire
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (I-S; WAL lead 40) **The retired floor at a data agreeing on its backend and snaps** (`openOk_congr`). -/
theorem floorRet_congr (γf : GName) {d d' : DA} (hdb : d'.db = d.db) (hs : d'.snaps = d.snaps) (pw : Prop) :
    floorRet (GF := GF) γf d pw ⊢ floorRet γf d' pw := by
  iintro #Hr
  iunfold floorRet at Hr
  icases Hr with ⟨%f, %γrc, %rc, #Hia, #Him, %hp⟩
  iunfold floorRet
  iexists f, γrc, rc
  iframe Hia Him
  ipureintro
  exact ⟨hp.1, ⟨by unfold floorDB; rw [hdb]; exact hp.2.1.1, hp.2.1.2⟩,
    fun k hk => openOkW_congr hdb hs pw _ (hp.2.2 k hk)⟩

/-- (I-S) **Producer, at the crash**: the floor's authority (`0 < f → pw`) and the receipt map, frozen. -/
theorem floorRet_freeze (E : CoPset) (γf γrc : GName) (f : Nat) (rc : GMap w64 Unit) (d : DA) (pw : Prop)
    (hrc : rcAtF γf γrc) (hf : ∀ j, j ≤ f → floorDB d j) (hfp : 0 < f → pw)
    (hr : ∀ k, rc !! k ≠ none → openOkW d pw (uint.nat k)) :
    monoNatAuthOwn (GF := GF) γf 1 f ∗ ghostMapAuth γrc 1 rc ⊢ |={E}=> floorRet γf d pw := by
  iintro ⟨Ha, Hm⟩
  imod inv_alloc floorRetN E (monoNatAuthOwn (GF := GF) γf 1 f) $$ [Ha] with #Hia
  · inext; iexact Ha
  imod inv_alloc floorRetN E (ghostMapAuth (GF := GF) γrc 1 rc) $$ [Hm] with #Him
  · inext; iexact Hm
  imodintro
  iunfold floorRet
  iexists f, γrc, rc
  iframe Hia Him
  ipureintro
  exact ⟨hrc, ⟨hf f (Nat.le_refl _), hfp⟩, hr⟩

/-- (I-S) **Producer at any crash arm** (WAL lead 30; `pw`, WAL lead 55): the floor's authority at `f` (`0 < f → pw`)
and the receipt rows of the data `d` before the crash, frozen as the floor retired beside the data `d'` the arm leaves,
given that every index at most `f` satisfies `floorDB` of `d'`, every image `d` held is `openOkW` of `d'`, and a removal's
receipt gives `pw` (`rmLiveB_pw`; a removed receipt is at most the floor, by its row's lower bound). The
`run`/`ropen`/`ren` arms instantiate `hf`/`hs` from their own bounds. -/
theorem floorRet_freezeAt (E : CoPset) (γf γrc : GName) (WLb : Nat → IProp GF) (f : Nat) (d d' : DA) (pw : Prop)
    (hrc : rcAtF γf γrc) (hf : ∀ j, j ≤ f → floorDB d' j) (hfp : 0 < f → pw)
    (hs : ∀ j, d.snaps !! j ≠ none → openOkW d' pw j) :
    (□ ∀ k, rmLiveB (GF := GF) γf WLb k -∗ ⌜pw⌝) ∗ monoNatAuthOwn (GF := GF) γf 1 f ∗ recRowB γrc γf WLb d ⊢
      |={E}=> floorRet γf d' pw := by
  iintro ⟨#Hpw, Ha, Hrow⟩
  iunfold recRowB at Hrow
  icases Hrow with ⟨%rc, Hm, -, #Hrows⟩
  ihave %hr : ⌜∀ k, rc !! k ≠ none → openOkW d' pw (uint.nat k)⌝ $$ [Ha]
  · iintro %k %hk
    icases Hrows $$ %k %hk with (%h | #Hrm)
    · ipureintro; exact hs _ h
    · ihave %hp := Hpw $$ %k Hrm
      iunfold rmLiveB at Hrm
      icases Hrm with ⟨-, #Hlb⟩
      ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat k) $$ Ha Hlb
      ipureintro; exact ⟨(hf _ hv.2).openOk, fun hn => absurd hp hn⟩
  iapply floorRet_freeze E γf γrc f rc d' pw hrc hf hfp hr
  iframe Ha Hm

/-- (I-S; WAL lead 55) **`floorRet_freezeAt` without positive-WAL evidence** (`pw := True`): what the crash arms
freeze until the floor row carries lead 53's `0 < f → □ HN` (then they freeze at `walSyncedIn (walOf w')`). -/
theorem floorRet_freezeAtT (E : CoPset) (γf γrc : GName) (WLb : Nat → IProp GF) (f : Nat) (d d' : DA)
    (hrc : rcAtF γf γrc) (hf : ∀ j, j ≤ f → floorDB d' j) (hs : ∀ j, d.snaps !! j ≠ none → openOk d' j) :
    monoNatAuthOwn (GF := GF) γf 1 f ∗ recRowB γrc γf WLb d ⊢ |={E}=> floorRet γf d' True := by
  iintro ⟨Ha, Hrow⟩
  iapply floorRet_freezeAt E γf γrc WLb f d d' True hrc hf (fun _ => trivial)
    (fun j hj => ⟨hs j hj, fun h => absurd trivial h⟩)
  iframe Ha Hrow
  iintro !> %k -
  ipureintro; trivial

/-- (I-S; WAL lead 87, lead 89) **The positive-WAL evidence `pw` a crash arm freezes the floor at**: the floor's
witness `floorNz γf` gives it (the member's HN wand). (WAL lead 89) No receipt wand: a removal's receipt at `k ≤ f`
is `0` or makes the floor positive, hence its witness (`floorRet_freezeNz`), so `pw` needs no bound `W` and holds at
`W* := WLb ∨ NRw`. Persistent. -/
def floorPw (γf : GName) (pw : Prop) : IProp GF :=
  iprop(□ (floorNz γf -∗ ⌜pw⌝))

instance floorPw_persistent (γf : GName) (pw : Prop) : Persistent (floorPw (GF := GF) γf pw) := by
  unfold floorPw; infer_instance

/-- (I-S; WAL lead 87) No evidence is needed for `pw := True`. -/
theorem floorPw_true (γf : GName) : ⊢ floorPw (GF := GF) γf True := by
  iunfold floorPw
  iintro !> -; ipureintro; trivial

/-- (I-S; WAL lead 87, lead 89) **Producer at any crash arm, from the floor row's witness**: `0 < f → pw` from the
row's `□ (⌜0 < f⌝ → floorNz γf)` and `floorPw`; a removal's receipt `k` is at most `f` (its lower bound), so it is
`0` (`openOk` at `0`) or `0 < f`, hence `pw`. At any bound `WLb`. -/
theorem floorRet_freezeNz (E : CoPset) (γf γrc : GName) (WLb : Nat → IProp GF) (f : Nat) (d d' : DA) (pw : Prop)
    (hrc : rcAtF γf γrc) (hf : ∀ j, j ≤ f → floorDB d' j)
    (hs : ∀ j, d.snaps !! j ≠ none → openOkW d' pw j) :
    floorPw (GF := GF) γf pw ∗ □ (⌜0 < f⌝ → floorNz (GF := GF) γf) ∗ monoNatAuthOwn (GF := GF) γf 1 f ∗
      recRowB γrc γf WLb d ⊢ |={E}=> floorRet γf d' pw := by
  iintro ⟨#Hpw, #Hnz, Ha, Hrow⟩
  iunfold floorPw at Hpw
  ihave %hfp : ⌜0 < f → pw⌝ $$ []
  · by_cases h0 : 0 < f
    · ihave #Hn := Hnz $$ %h0
      ihave %hp := Hpw $$ Hn
      ipureintro; exact fun _ => hp
    · ipureintro; exact fun h => absurd h h0
  iunfold recRowB at Hrow
  icases Hrow with ⟨%rc, Hm, -, #Hrows⟩
  ihave %hr : ⌜∀ k, rc !! k ≠ none → openOkW d' pw (uint.nat k)⌝ $$ [Ha]
  · iintro %k %hk
    icases Hrows $$ %k %hk with (%h | #Hrm)
    · ipureintro; exact hs _ h
    · iunfold rmLiveB at Hrm
      icases Hrm with ⟨-, #Hlb⟩
      ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat k) $$ Ha Hlb
      ipureintro
      refine ⟨(hf _ hv.2).openOk, fun hn => .inl ?_⟩
      exact Classical.byContradiction fun h0 => hn (hfp (by have := hv.2; omega))
  iapply floorRet_freeze E γf γrc f rc d' pw hrc hf hfp hr
  iframe Ha Hm

/-- A generation floor receipt survives through the actual database index.
A snapshot map entry alone would not justify spending a claim at restart. -/
theorem floorRet_db (E : CoPset) (hE : ↑floorRetN ⊆ E) (γf : GName) (d : DA) (pw : Prop) (j : Nat) :
    floorRet (GF := GF) γf d pw ∗ monoNatLbOwn γf j ⊢ |={E}=> ⌜floorDB d j ∧ (0 < j → pw)⌝ := by
  iintro ⟨#Hr, #Hlb⟩
  iunfold floorRet at Hr
  icases Hr with ⟨%f, %γrc, %rc, #Hia, -, %hp⟩
  iinv Hia with >Ha Hclose
  ihave %hv := monoNatLbOwn_valid γf 1 f j $$ Ha Hlb
  imod Hclose $$ Ha with -
  imodintro
  ipureintro
  exact ⟨hp.2.1.1.mono hv.2, fun h => hp.2.1.2 (Nat.lt_of_lt_of_le h hv.2)⟩

/-- (I-S) **Consumer, at the next open**: a certificate at the retired floor is `openOkW` of the data the crash left. -/
theorem floorRet_open (E : CoPset) (hE : ↑floorRetN ⊆ E) (γs γf : GName) (d : DA) (pw : Prop) (x : w64) :
    floorRet (GF := GF) γf d pw ∗ bkImage.srvSnapSd γs γf x ⊢ |={E}=> ⌜openOkW d pw (uint.nat x)⌝ := by
  iintro ⟨#Hr, Hc⟩
  iunfold floorRet at Hr
  icases Hr with ⟨%f, %γrc, %rc, #Hia, #Him, %hp⟩
  obtain ⟨hrc, hf, hrr⟩ := hp
  iunfold bkImage.srvSnapSd at Hc
  icases Hc with (⟨#Hrec, -⟩ | #Hlb)
  · iunfold bkImage.snapRecF at Hrec
    icases Hrec with ⟨%γ', %h', #He⟩
    have e := rcAtF_agree h' hrc
    subst e
    iinv Him with >Hm Hclose
    ihave %hl := ghost_map_lookup $$ Hm He
    imod Hclose $$ Hm with -
    imodintro
    ipureintro; exact hrr x (by simp [hl])
  · iinv Hia with >Ha Hclose
    ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat x) $$ Ha Hlb
    imod Hclose $$ Ha with -
    imodintro
    ipureintro
    refine ⟨(hf.1.mono hv.2).openOk, fun hn => .inl ?_⟩
    exact Nat.eq_zero_of_le_zero (Nat.le_trans hv.2 (Nat.le_of_not_lt (fun h => hn (hf.2 h))))

/-- (I-S) **The conversion at the next open** (WAL lead 30; codex-1 #92 7677494578; `pw`, WAL lead 55): a certificate
at the retired floor `γf` is, at the new floor `γf'`, re-certified where the open re-certifies (`dataOpenB_pin`'s `hA`
arms `0` and a held image), or, beside `pw`, at most the opened backend's stored index. -/
theorem floorRet_convert (E : CoPset) (hE : ↑floorRetN ⊆ E) (γs γf γf' : GName) (d : DA) (pw : Prop) (x : w64) :
    floorRet (GF := GF) γf d pw ∗ bkImage.srvSnapSd γs γf x ∗
      □ (∀ j, ⌜j = 0 ∨ d.snaps !! j ≠ none⌝ → Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γf') j) ⊢
      |={E}=> Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γf') (uint.nat x) ∨
        ⌜pw ∧ ∃ D, d.db = some D ∧ uint.nat x ≤ uint.nat (metaIdx D)⌝ := by
  iintro ⟨#Hr, Hc, #Hn⟩
  imod floorRet_open E hE γs γf d pw x $$ [Hr Hc] with %h
  · iframe Hr Hc
  imodintro
  obtain ⟨ho, hn⟩ := h
  by_cases hp : pw
  · rcases ho with h | h | h
    · ileft; iapply Hn; ipureintro; exact .inl h
    · iright; ipureintro; exact ⟨hp, h⟩
    · ileft; iapply Hn; ipureintro; exact .inr h
  · ileft; iapply Hn; ipureintro; exact hn hp

end retire

end Skel
end etcd_dist
end EtcdGrove
end Perennial
