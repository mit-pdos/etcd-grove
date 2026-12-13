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
* `floorRet_freezeRow`: the same from the store's own rows (`bornFloor`'s bound at the data the crash keeps, and
  `recRowB`'s per-receipt row), at a crash that keeps the data's snaps and backend (the `rest` arm).
* `floorRet_open`: the consumer at the next open: an old certificate is `openOk` of the opened data.

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBorn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornStage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalKeepK

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std backend

section retire
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (I-S) The invariants' namespace of the retired floors. -/
def floorRetN : Namespace := nroot.@"floorRet"

/-- (I-S) **A record index the opened data certifies** (`dataOpenB_pin`'s `hA`): `0`, at most the held backend's
stored index, or a held received image. -/
def openOk (d : DA) (j : Nat) : Prop :=
  j = 0 ∨ (∃ D, d.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ d.snaps !! j ≠ none

/-- (I-S) **The floor `γf` retired at the crash that left `d`**: its authority frozen at `f`, its receipt map frozen
at `rc`, every index at most `f` and every receipt in `rc` `openOk` of `d`. Persistent. -/
def floorRet (γf : GName) (d : DA) : IProp GF :=
  iprop(∃ (f : Nat) (γrc : GName) (rc : GMap w64 Unit),
    inv floorRetN (monoNatAuthOwn γf 1 f) ∗ inv floorRetN (ghostMapAuth γrc 1 rc) ∗
    ⌜rcAtF γf γrc ∧ (∀ j, j ≤ f → openOk d j) ∧ ∀ k, rc !! k ≠ none → openOk d (uint.nat k)⌝)

instance floorRet_persistent (γf : GName) (d : DA) : Persistent (floorRet (GF := GF) γf d) := by
  unfold floorRet; infer_instance

/-- (I-S; WAL lead 40) **`openOk` reads only the data's backend and snaps**: the same at any `d'` agreeing on them
(the `{… with prov := none}` successors of the crash cores, and a rest crash before the next open). -/
theorem openOk_congr {d d' : DA} (hdb : d'.db = d.db) (hs : d'.snaps = d.snaps) (j : Nat) :
    openOk d j → openOk d' j := by
  unfold openOk; rw [hdb, hs]; exact id

/-- (I-S; WAL lead 40) **The retired floor at a data agreeing on its backend and snaps** (`openOk_congr`). -/
theorem floorRet_congr (γf : GName) {d d' : DA} (hdb : d'.db = d.db) (hs : d'.snaps = d.snaps) :
    floorRet (GF := GF) γf d ⊢ floorRet γf d' := by
  iintro #Hr
  iunfold floorRet at Hr
  icases Hr with ⟨%f, %γrc, %rc, #Hia, #Him, %hp⟩
  iunfold floorRet
  iexists f, γrc, rc
  iframe Hia Him
  ipureintro
  exact ⟨hp.1, fun j hj => openOk_congr hdb hs j (hp.2.1 j hj),
    fun k hk => openOk_congr hdb hs _ (hp.2.2 k hk)⟩

/-- (I-S) **Producer, at the crash**: the floor's authority and its receipt map, frozen. -/
theorem floorRet_freeze (E : CoPset) (γf γrc : GName) (f : Nat) (rc : GMap w64 Unit) (d : DA)
    (hrc : rcAtF γf γrc) (hf : ∀ j, j ≤ f → openOk d j) (hr : ∀ k, rc !! k ≠ none → openOk d (uint.nat k)) :
    monoNatAuthOwn (GF := GF) γf 1 f ∗ ghostMapAuth γrc 1 rc ⊢ |={E}=> floorRet γf d := by
  iintro ⟨Ha, Hm⟩
  imod inv_alloc floorRetN E (monoNatAuthOwn (GF := GF) γf 1 f) $$ [Ha] with #Hia
  · inext; iexact Ha
  imod inv_alloc floorRetN E (ghostMapAuth (GF := GF) γrc 1 rc) $$ [Hm] with #Him
  · inext; iexact Hm
  imodintro
  iunfold floorRet
  iexists f, γrc, rc
  iframe Hia Him
  ipureintro; exact ⟨hrc, hf, hr⟩

/-- (I-S) **Producer from the store's rows** (the `rest` arm: the crash keeps `d`): `bornFloor`'s bound at the held
backend and `recRowB`'s rows (a recorded receipt is a held image, or removed, and so at most the floor). -/
theorem floorRet_freezeRow (E : CoPset) (γf γrc : GName) (WLb : Nat → IProp GF) (d : DA) (D : Data)
    (hD : d.db = some D) (hrc : rcAtF γf γrc) :
    bornFloor (GF := GF) γf D D ∗ recRowB γrc γf WLb d ⊢ |={E}=> floorRet γf d := by
  iintro ⟨Hfl, Hrow⟩
  iunfold bornFloor at Hfl
  icases Hfl with ⟨%f, Ha, %hf⟩
  iunfold recRowB at Hrow
  icases Hrow with ⟨%rc, Hm, -, #Hrows⟩
  have hfo : ∀ j, j ≤ f → openOk d j := fun j hj => .inr (.inl ⟨D, hD, by omega⟩)
  ihave %hr : ⌜∀ k, rc !! k ≠ none → openOk d (uint.nat k)⌝ $$ [Ha]
  · iintro %k %hk
    icases Hrows $$ %k %hk with (%hs | Hrm)
    · ipureintro; exact .inr (.inr hs)
    · iunfold rmLiveB at Hrm
      icases Hrm with ⟨-, #Hlb⟩
      ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat k) $$ Ha Hlb
      ipureintro; exact hfo _ hv.2
  iapply floorRet_freeze E γf γrc f rc d hrc hfo hr
  iframe Ha Hm

/-- (I-S) **Producer at any crash arm** (WAL lead 30): the floor's authority at `f` and the receipt rows of the data
`d` before the crash, frozen as the floor retired beside the data `d'` the arm leaves, given that every index at most
`f` and every image `d` held is `openOk` of `d'` (a removed receipt is at most the floor, by its row's lower bound). The
`run`/`ropen`/`ren` arms instantiate `hf`/`hs` from their own bounds (`f ≤ metaIdx` of both images, snaps kept above
the backend's index). -/
theorem floorRet_freezeAt (E : CoPset) (γf γrc : GName) (WLb : Nat → IProp GF) (f : Nat) (d d' : DA)
    (hrc : rcAtF γf γrc) (hf : ∀ j, j ≤ f → openOk d' j)
    (hs : ∀ j, d.snaps !! j ≠ none → openOk d' j) :
    monoNatAuthOwn (GF := GF) γf 1 f ∗ recRowB γrc γf WLb d ⊢ |={E}=> floorRet γf d' := by
  iintro ⟨Ha, Hrow⟩
  iunfold recRowB at Hrow
  icases Hrow with ⟨%rc, Hm, -, #Hrows⟩
  ihave %hr : ⌜∀ k, rc !! k ≠ none → openOk d' (uint.nat k)⌝ $$ [Ha]
  · iintro %k %hk
    icases Hrows $$ %k %hk with (%h | Hrm)
    · ipureintro; exact hs _ h
    · iunfold rmLiveB at Hrm
      icases Hrm with ⟨-, #Hlb⟩
      ihave %hv := monoNatLbOwn_valid γf 1 f (uint.nat k) $$ Ha Hlb
      ipureintro; exact hf _ hv.2
  iapply floorRet_freeze E γf γrc f rc d' hrc hf hr
  iframe Ha Hm

/-- (I-S) **Consumer, at the next open**: a certificate at the retired floor is `openOk` of the data the crash left. -/
theorem floorRet_open (E : CoPset) (hE : ↑floorRetN ⊆ E) (γs γf : GName) (d : DA) (x : w64) :
    floorRet (GF := GF) γf d ∗ bkImage.srvSnapSd γs γf x ⊢ |={E}=> ⌜openOk d (uint.nat x)⌝ := by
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
    ipureintro; exact hf _ hv.2

/-- (I-S) **The conversion at the next open** (WAL lead 30; codex-1 #92 7677494578: the old `srvSnapSd` arm converted at
the data open): a certificate at the retired floor `γf` is, at the new floor `γf'`, re-certified where the open
re-certifies (`dataOpenB_pin`'s `hA` arms `0` and a held image), or at most the opened backend's stored index. -/
theorem floorRet_convert (E : CoPset) (hE : ↑floorRetN ⊆ E) (γs γf γf' : GName) (d : DA) (x : w64) :
    floorRet (GF := GF) γf d ∗ bkImage.srvSnapSd γs γf x ∗
      □ (∀ j, ⌜j = 0 ∨ d.snaps !! j ≠ none⌝ → Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γf') j) ⊢
      |={E}=> Perennial.EtcdGrove.Robust.SDK (bkImage.srvSnapSd γs γf') (uint.nat x) ∨
        ⌜∃ D, d.db = some D ∧ uint.nat x ≤ uint.nat (metaIdx D)⌝ := by
  iintro ⟨#Hr, Hc, #Hn⟩
  imod floorRet_open E hE γs γf d x $$ [Hr Hc] with %h
  · iframe Hr Hc
  imodintro
  rcases h with h | h | h
  · ileft; iapply Hn; ipureintro; exact .inl h
  · iright; ipureintro; exact h
  · ileft; iapply Hn; ipureintro; exact .inr h

end retire

end Skel
end etcd_dist
end EtcdGrove
end Perennial
