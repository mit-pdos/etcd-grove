/- Lean-first (no Rocq counterpart).

(hKBnone design, point (4), `/shared/tmp/ps2/s0/kbnone-design.md`; E review #84 7589932522) **A member-wide,
resettable witness of `DataCl.KBnone`.** `P.cl` is fixed for the member, while `wal.Create`'s one-shot `γc` is a run's
(`SrvKN.γc`, allocated at each boot). So the member's client points both its payload and its `.none` witness at the
current run's `γc` through a member-wide pin `γrun` (a ghost variable over the run's `γc` name, in halves):
- `kbRunNone γrun := ∃ γc, ghostVar γrun ½ γc ∗ dghostVar γc (own 1) none` (`DataCl.KBnone`);
- `kbRunC γrun Dl Dc := ∃ k, ghostVar γrun ½ k.γc ∗ srvKBF k Dl Dc` (`DataCl.KBc`).
Proved here: `DataCl.KBpre` at `C := ⟨bkPreImage⟩` (`kbRun_KBpre`, the pins agree, then `srvKBF_KBpre`), the payload's
`KBat`/`KBord` (`kbRunC_at`, `kbRunC_KBord`), the allocation (`kbRun_alloc`), `Create`'s shot (`kbRun_shoot`) and the
reset (`kbRun_reset`: at a durably removed backend, `removeBackendDurably` then `Discard`, etcd fork `ffcd2bf`
`server/etcdserver/bootstrap.go:93-96`, the payload's half and the shot side re-point to a fresh `γc`, giving
`kbRunNone` back). A check of the design's satisfiability, not used by any result yet. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.DataClWitness
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Iris.ProofMode Fs backend go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section kbrun
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The member's `.none` witness** (`DataCl.KBnone`): the pin's half at the current run's `γc`, unshot. -/
def kbRunNone (γrun : GName) : IProp GF :=
  iprop(∃ γc : GName, ghostVar γrun (1 : Qp).half γc ∗ dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT))

/-- **The shot side** (after `wal.Create`'s end): the pin's half at a shot `γc`. -/
def kbRunShot (γrun : GName) : IProp GF :=
  iprop(∃ (γc : GName) (key : SrvOpenKeyT), ghostVar γrun (1 : Qp).half γc ∗
    dghostVar γc DFrac.discard (some key))

/-- **The owner's side** (`DataClF.KBown`): the pin's other half at the current run's `γc`, for the next run's payload
(`kbRun_fresh`). -/
def kbRunOwn (γrun : GName) : IProp GF := iprop(∃ γc : GName, ghostVar γrun (1 : Qp).half γc)

/-- (#92 D28 (1); C2, E #92 7612904163; P15 option 2 + 3, E #92 7615977442) **A run's certificate names**: the cluster
and boot log of raft's names (all the image map `bkImgAny` reads of them: not the registry `reg`, which a restart
allocates after its data store), the request names, the stored index's lower bounds `γq`, the persisted-index floor
`γpf` (what `srvICK`, `srvOutK` and `srvKB`'s bounds are written in), and (P15) the payload's phase `γph` (a mono-nat:
0 before `wal.Create`'s shot, 1 boot data with `γc` shot, 2 born), all fresh at each boot's allocation. -/
abbrev SrvCKey : Type 1 := (Cluster × List EntryM) × ReqNames × GName × GName × GName

/-- the key's stored-index name -/
abbrev SrvCKey.q (c : SrvCKey) : GName := c.2.2.1
/-- the key's persisted-index floor -/
abbrev SrvCKey.pf (c : SrvCKey) : GName := c.2.2.2.1
/-- (P15) the key's phase -/
abbrev SrvCKey.ph (c : SrvCKey) : GName := c.2.2.2.2

/-- (#92 D28 (1)) the run's names of `k`, with the phase name `γph` -/
abbrev srvCKeyOf (k : SrvKN GF) (γph : GName) : SrvCKey := ((k.γ.cl, k.γ.boot), k.ρo, k.γq, k.γpf, γph)

/-- (#92 D28 (1) C2) raft's names a key's image map is read at (only their cluster and boot log matter) -/
abbrev srvCKeyγ (c : SrvCKey) : SrvRaft := { c.2.1.rd.raft.raft with cl := c.1.1, boot := c.1.2 }

/-- (local: `crashK.bkImgAny_timeless` is not imported here) -/
instance kbRun_bkImgAny_timeless (γ : SrvRaft) (ρ : ReqNames) (D : Data) : Timeless (bkImgAny (GF := GF) γ ρ D) := by
  unfold bkImgAny bkImg confRowW; infer_instance

/-- The image map at a run's key reads the run's names (only their cluster and boot log matter). -/
theorem bkImgAny_keyOf (k : SrvKN GF) (γph : GName) (D : Data) :
    bkImgAny (GF := GF) (srvCKeyγ (srvCKeyOf k γph)) k.ρo D = bkImgAny k.γ k.ρo D := by
  unfold srvCKeyγ srvCKeyOf bkImgAny bkImg; rfl

/-- (P15 option 2 + 3) **A born datum at names `c`**: an image of the key's writer, or boot data (index 0), with the
stored index's lower bound at it. -/
def kbBorn (c : SrvCKey) (D : Data) : IProp GF :=
  iprop((□ bkImgAny (srvCKeyγ c) c.2.1 D ∨ ⌜bkBootData D⌝) ∗ monoNatLbOwn c.q (uint.nat (metaIdxOf D)))

/-- (P15 option 2 + 3) **The payload's arm at phase `p`**: a pre-image pair (0); with `γc` shot, a boot-data pair (1)
or an ordered pair of born data (2). -/
def kbArm (γc : GName) (c : SrvCKey) (p : Nat) (Dl Dc : Data) : IProp GF :=
  iprop(⌜p = 0 ∧ bkPreImage Dl ∧ bkPreImage Dc ∧ (Robust.dbLive Dl → Robust.dbLive Dc)⌝ ∨
    (∃ key : SrvOpenKeyT, dghostVar γc DFrac.discard (some key)) ∗
      (⌜p = 1 ∧ bkBootData Dl ∧ bkBootData Dc ∧ (Robust.dbLive Dl → Robust.dbLive Dc)⌝ ∨
        ⌜p = 2 ∧ kbOrd Dl Dc⌝ ∗ kbBorn c Dl ∗ kbBorn c Dc))

/-- (#92 D28 (1); P15 option 2 + 3, E #92 7615977442) **The member's payload at the run's names `c`**: the pin's half at
the run's `γc`, the key's phase authority at `p` and floor authority at `pf` (at most both data's index), and the arm at
`p`. The authorities are the payload's in every arm, so that the birth (1 → 2) and a resync run inside `kbStepI` and
`kbSyncI` on the payload alone. -/
def kbRunK (γrun : GName) (c : SrvCKey) (Dl Dc : Data) : IProp GF :=
  iprop(∃ (γc : GName) (p pf : Nat), ghostVar γrun (1 : Qp).half γc ∗ monoNatAuthOwn c.ph 1 p ∗
    monoNatAuthOwn c.pf 1 pf ∗ ⌜pf ≤ uint.nat (metaIdxOf Dl) ∧ pf ≤ uint.nat (metaIdxOf Dc)⌝ ∗ kbArm γc c p Dl Dc)

/-- **The member's payload** (`DataCl.KBc`): at some run's names. -/
def kbRunC (γrun : GName) (Dl Dc : Data) : IProp GF := iprop(∃ c : SrvCKey, kbRunK γrun c Dl Dc)

instance kbBorn_timeless (c : SrvCKey) (D : Data) : Timeless (kbBorn (GF := GF) c D) := by
  unfold kbBorn; infer_instance

instance kbBorn_persistent (c : SrvCKey) (D : Data) : Persistent (kbBorn (GF := GF) c D) := by
  unfold kbBorn; infer_instance

instance kbArm_timeless (γc : GName) (c : SrvCKey) (p : Nat) (Dl Dc : Data) :
    Timeless (kbArm (GF := GF) γc c p Dl Dc) := by
  unfold kbArm; infer_instance

instance kbRunK_timeless (γrun : GName) (c : SrvCKey) (Dl Dc : Data) : Timeless (kbRunK (GF := GF) γrun c Dl Dc) := by
  unfold kbRunK; infer_instance

instance kbRunC_timeless (γrun : GName) (Dl Dc : Data) : Timeless (kbRunC (GF := GF) γrun Dl Dc) := by
  unfold kbRunC; infer_instance

/-- With `γc` unshot, the arm is the pre-image arm (the others hold `γc` shot); the witness is given back. -/
theorem kbArm_unshot (γc : GName) (c : SrvCKey) (p : Nat) (Dl Dc : Data) :
    kbArm (GF := GF) γc c p Dl Dc ∗ dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ⊢
      ⌜p = 0 ∧ bkPreImage Dl ∧ bkPreImage Dc ∧ (Robust.dbLive Dl → Robust.dbLive Dc)⌝ ∗
        dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) := by
  unfold kbArm
  iintro ⟨(%h | ⟨⟨%key, #Hk⟩, -⟩), Hc⟩
  · iframe Hc; ipureintro; exact h
  · ihave %he := dghostVar_agree γc _ _ _ _ $$ Hc Hk
    cases he

/-- **The arm at one of its two data**. -/
theorem kbArm_at (γc : GName) (c : SrvCKey) (p : Nat) (Dl Dc D : Data) (hD : D = Dl ∨ D = Dc) :
    kbArm (GF := GF) γc c p Dl Dc ⊢ kbArm γc c p D D := by
  unfold kbArm
  iintro (%h | ⟨#Hk, (%h | ⟨%h, #Hl, #Hc⟩)⟩)
  · ileft; ipureintro
    rcases hD with rfl | rfl
    · exact ⟨h.1, h.2.1, h.2.1, id⟩
    · exact ⟨h.1, h.2.2.1, h.2.2.1, id⟩
  · iright; iframe Hk; ileft; ipureintro
    rcases hD with rfl | rfl
    · exact ⟨h.1, h.2.1, h.2.1, id⟩
    · exact ⟨h.1, h.2.2.1, h.2.2.1, id⟩
  · iright; iframe Hk; iright
    rcases hD with rfl | rfl
    · isplitr; · ipureintro; exact ⟨h.1, kbOrd_refl _⟩
      isplitr
      · iexact Hl
      · iexact Hl
    · isplitr; · ipureintro; exact ⟨h.1, kbOrd_refl _⟩
      isplitr
      · iexact Hc
      · iexact Hc

/-- **The arm's pair is ordered** (`DataCl.KBord`). -/
theorem kbArm_ord (γc : GName) (c : SrvCKey) (p : Nat) (Dl Dc : Data) :
    kbArm (GF := GF) γc c p Dl Dc ⊢ ⌜kbOrd Dl Dc⌝ := by
  unfold kbArm
  iintro (%h | ⟨-, (%h | ⟨%h, -, -⟩)⟩)
  · ipureintro
    have h1 := bkPreImage_metaIdxOf h.2.1
    have h2 := bkPreImage_metaIdxOf h.2.2.1
    exact ⟨Nat.le_of_eq (by rw [h1, h2]), h.2.2.2⟩
  · ipureintro
    have h1 : metaIdxOf Dl = W64 0 := h.2.1
    have h2 : metaIdxOf Dc = W64 0 := h.2.2.1
    exact ⟨Nat.le_of_eq (by rw [h1, h2]), h.2.2.2⟩
  · ipureintro; exact h.2

/-- **`DataCl.KBpre` at the member-wide witness** (`C := ⟨bkPreImage⟩`): the two halves of the pin agree on the run's
`γc`, unshot, which leaves the pre-image arm. -/
theorem kbRun_KBpre (γrun : GName) (D : Data) :
    kbRunC (GF := GF) γrun D D ∗ kbRunNone γrun ⊢ ⌜bkPreImage D⌝ := by
  unfold kbRunC kbRunK kbRunNone
  iintro ⟨⟨%c, %γc, %p, %pf, Hp1, -, -, -, HA⟩, ⟨%γc', Hp2, Hc⟩⟩
  ihave %he := ghostVar_agree γrun _ _ _ _ $$ Hp1 Hp2
  subst he
  icases kbArm_unshot γc c p D D $$ [HA Hc] with ⟨%h, -⟩
  · iframe HA Hc
  ipureintro; exact h.2.1

/-- (#92 D28 (1) (k2b)) **`DataClF.KBkat` at the member's payload**. -/
theorem kbRunK_at (γrun : GName) (c : SrvCKey) (Dl Dc D : Data) (hD : D = Dl ∨ D = Dc) :
    kbRunK (GF := GF) γrun c Dl Dc ⊢ kbRunK γrun c D D := by
  unfold kbRunK
  iintro ⟨%γc, %p, %pf, Hp, Hph, Hpf, %hpf, HA⟩
  iexists γc, p, pf
  iframe Hp Hph Hpf
  isplitr [HA]
  · ipureintro; rcases hD with rfl | rfl <;> omega
  iapply kbArm_at γc c p Dl Dc D hD $$ HA

/-- **`DataCl.KBat` at the member's payload**. -/
theorem kbRunC_at (γrun : GName) (Dl Dc D : Data) (hD : D = Dl ∨ D = Dc) :
    kbRunC (GF := GF) γrun Dl Dc ⊢ kbRunC γrun D D := by
  unfold kbRunC
  iintro ⟨%c, HK⟩
  iexists c
  iapply kbRunK_at γrun c Dl Dc D hD $$ HK

/-- **`DataCl.KBord` at the member's payload** (`idx := uint.nat ∘ metaIdxOf`). -/
theorem kbRunC_KBord (γrun : GName) (Dl Dc : Data) :
    kbRunC (GF := GF) γrun Dl Dc ⊢ ⌜(fun D => uint.nat (metaIdxOf D)) Dl ≤ (fun D => uint.nat (metaIdxOf D)) Dc ∧
      (Robust.dbLive Dl → Robust.dbLive Dc)⌝ := by
  unfold kbRunC kbRunK
  iintro ⟨%c, %γc, %p, %pf, -, -, -, -, HA⟩
  ihave %h := kbArm_ord γc c p Dl Dc $$ HA
  ipureintro; exact h

/-- **The allocation** (a member's first start): a fresh pin at a fresh `γc`, unshot; the witness, and the owner's
half. -/
theorem kbRun_alloc :
    ⊢ |==> ∃ γrun γc : GName, kbRunNone (GF := GF) γrun ∗ ghostVar γrun (1 : Qp).half γc := by
  iintro
  imod (dghostVar_alloc (GF := GF) (none : Option SrvOpenKeyT)) with ⟨%γc, Hc⟩
  imod (ghostVar_alloc (GF := GF) γc) with ⟨%γrun, Hp⟩
  icases ghostVar_split γrun γc (1 : Qp).half (1 : Qp).half $$ [Hp] with ⟨Hp1, Hp2⟩
  · rw [Qp.half_add_half]; iexact Hp
  imodintro
  iexists γrun, γc
  unfold kbRunNone
  isplitl [Hp1 Hc]
  · iexists γc
    iframe Hp1 Hc
  · iframe Hp2

/-- **`wal.Create`'s shot** (its end, after `Fsync(pdir)`, wal.go:269): the witness's `γc` is shot at the run's open
key, leaving the shot side. -/
theorem kbRun_shoot (γrun : GName) (key : SrvOpenKeyT) :
    ⊢ kbRunNone (GF := GF) γrun ==∗ kbRunShot γrun := by
  unfold kbRunNone kbRunShot
  iintro ⟨%γc, Hp, Hc⟩
  imod (dghostVar_update (GF := GF) (some key) γc none) $$ Hc with Hc
  imod (dghostVar_persist (GF := GF) γc 1 (some key)) $$ Hc with #Hc
  imodintro
  iexists γc, key
  iframe Hp Hc

/-- **The reset from the owner's half** (`DataClF.KBreset`; E #84 7590866513): the owner's half and the shot side re-point
the pin to a fresh unshot `γc`, the owner's half kept at it. -/
theorem kbRun_resetO (γrun : GName) :
    ⊢ kbRunOwn (GF := GF) γrun ∗ kbRunShot γrun -∗ |==> (kbRunNone γrun ∗ kbRunOwn γrun) := by
  unfold kbRunShot kbRunNone kbRunOwn
  iintro ⟨⟨%γc0, Hp1⟩, ⟨%γc, %key, Hp2, -⟩⟩
  imod (dghostVar_alloc (GF := GF) (none : Option SrvOpenKeyT)) with ⟨%γc', Hc⟩
  imod (ghostVar_update_halves (GF := GF) γc' γrun γc0 γc) $$ Hp1 Hp2 with ⟨Hp1, Hp2⟩
  imodintro
  isplitl [Hp1 Hc]
  · iexists γc'
    iframe Hp1 Hc
  · iexists γc'
    iframe Hp2

/-- **The payload dropped keeps the owner's half** (`DataCl.KBdrop`; the key's authorities go with the payload). -/
theorem kbRun_drop (γrun : GName) (Dl Dc : Data) : kbRunC (GF := GF) γrun Dl Dc ⊢ kbRunOwn γrun := by
  unfold kbRunC kbRunK kbRunOwn
  iintro ⟨%c, %γc, %p, %pf, Hp, -⟩
  iexists γc
  iexact Hp

/-- `kbRun_alloc` at `DataClF.KBalloc`'s form. -/
theorem kbRun_allocO : ⊢ |==> ∃ γrun : GName, kbRunNone (GF := GF) γrun ∗ kbRunOwn γrun := by
  imod (kbRun_alloc (GF := GF)) with ⟨%γrun, %γc, Hn, Ho⟩
  imodintro
  iexists γrun
  iframe Hn
  unfold kbRunOwn
  iexists γc
  iexact Ho

theorem kbRunK_c (γrun : GName) (c : SrvCKey) (Dl Dc : Data) : kbRunK (GF := GF) γrun c Dl Dc ⊢ kbRunC γrun Dl Dc := by
  unfold kbRunC
  iintro HK
  iexists c
  iexact HK

theorem kbRunC_k (γrun : GName) (Dl Dc : Data) : kbRunC (GF := GF) γrun Dl Dc ⊢ ∃ c, kbRunK γrun c Dl Dc := by
  unfold kbRunC
  iintro H
  iexact H

/-- (#92 D28 (1)) **The commit certificate of an image at names `c`** (`srvICKF` at `c`'s fields). -/
def srvICKc (c : SrvCKey) (Dn S : Data) : IProp GF :=
  iprop((□ bkImgAny (srvCKeyγ c) c.2.1 S ∗ ⌜uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf S)⌝ ∗
    monoNatLbOwn c.q (uint.nat (metaIdxOf S))) ∗ ⌜Robust.dbLive Dn → Robust.dbLive S⌝)

theorem srvICKc_eq (k : SrvKN GF) (γph : GName) : srvICKc (srvCKeyOf k γph) = srvICKF k := by
  funext Dn S; unfold srvICKc srvICKF srvICK srvCKeyOf srvCKeyγ SrvCKey.q bkImgAny bkImg; rfl

/-- (#92 D28 (1)) **The sync output at names `c`** (`srvOutK` at `c`'s floor). -/
def srvOutKc (c : SrvCKey) (D : Data) : IProp GF := monoNatLbOwn c.pf (uint.nat (metaIdxOf D))

theorem srvOutKc_eq (k : SrvKN GF) (γph : GName) : srvOutKc (srvCKeyOf k γph) = srvOutK k := by
  funext D; unfold srvOutKc srvOutK srvCKeyOf SrvCKey.pf; rfl

/-- (P15 option 2 + 3, E #92 7615977442) **The payload's commit certificate at names `c`** (`DataClF.ICk`): the new
committed data a pre-image (before `wal.Create`'s shot; `CreateMetaBucket`'s commit, a defrag of it, the identity step),
or, once the phase mark is at least 1 (`γc` shot: minted by the member's `kbIcLaw`), boot data (index 0: Finalize's
member buckets before NewServer's, bootstrap.go:130/:588) or an image (`srvICKc`). -/
def kbIC (c : SrvCKey) (Dn S : Data) : IProp GF :=
  iprop(⌜bkPreImage Dn ∧ bkPreImage S ∧ (Robust.dbLive Dn → Robust.dbLive S)⌝ ∨
    (monoNatLbOwn c.ph 1 ∗ ⌜bkBootData Dn ∧ bkBootData S ∧ (Robust.dbLive Dn → Robust.dbLive S)⌝) ∨
    (monoNatLbOwn c.ph 1 ∗ srvICKc c Dn S))

/-- (P15 option 2 + 3) **The key's fresh authorities** (`DataClF.Pk`): the phase and floor at 0. -/
def kbPk (c : SrvCKey) : IProp GF := iprop(monoNatAuthOwn c.ph 1 0 ∗ monoNatAuthOwn c.pf 1 0)

/-- (P15 Rk0 amendment, E #92 7616683280) **`DataClF.KBkexcl`**: the key's fresh authorities and a payload at the key
exclude each other (the payload holds the key's phase authority in every arm). -/
theorem kbRunK_excl (γrun : GName) (c : SrvCKey) (D : Data) :
    kbPk (GF := GF) c ∗ kbRunK γrun c D D ⊢ False := by
  unfold kbPk kbRunK
  iintro ⟨⟨Hph, -⟩, ⟨%γc, %p, %pf, -, Hph', -⟩⟩
  iapply monoNatAuthOwn_exclusive c.ph 0 p $$ Hph Hph'

/-- (P15 option 2 + 3) **`DataClF.KBfresh`**: the owner's half and the key's fresh authorities make the payload at an
empty backend (phase 0, `bkPreImage ∅`). -/
theorem kbRun_fresh (γrun : GName) (c : SrvCKey) :
    kbRunOwn (GF := GF) γrun ∗ kbPk c ⊢ |==> kbRunK γrun c ∅ ∅ := by
  unfold kbRunOwn kbPk kbRunK kbArm
  iintro ⟨⟨%γc, Hp⟩, Hph, Hpf⟩
  imodintro
  iexists γc, 0, 0
  iframe Hp Hph Hpf
  isplitr
  · ipureintro; omega
  ileft; ipureintro
  exact ⟨rfl, Or.inl rfl, Or.inl rfl, id⟩

/-- (P15 option 2 + 3) **`DataClF.KBout`**: the floor's authority bounds every sync output by both data's index. -/
theorem kbRunK_out (γrun : GName) (c : SrvCKey) (Dl Dc D : Data) :
    kbRunK (GF := GF) γrun c Dl Dc ∗ srvOutKc c D ⊢
      ⌜uint.nat (metaIdxOf D) ≤ uint.nat (metaIdxOf Dl) ∧ uint.nat (metaIdxOf D) ≤ uint.nat (metaIdxOf Dc)⌝ := by
  unfold kbRunK srvOutKc
  iintro ⟨⟨%γc, %p, %pf, -, -, Hpf, %hpf, -⟩, Hlb⟩
  ihave %h := monoNatLbOwn_valid c.pf 1 pf _ $$ Hpf Hlb
  ipureintro; omega

/-- (#92 P15 KBsync, E #92 7615595371) **`DataClF.KBsync` at the member's payload**: the floor raised to the committed
data's index (at most it), the arm read at the committed data. -/
theorem kbRunK_sync (γrun : GName) (c : SrvCKey) : ⊢ kbSyncI (kbRunK (GF := GF) γrun c) (srvOutKc c) := by
  unfold kbSyncI
  iintro !> %Dl %Dn HK
  ihave HK := kbRunK_at γrun c Dl Dn Dn (Or.inr rfl) $$ HK
  unfold kbRunK
  icases HK with ⟨%γc, %p, %pf, Hp, Hph, Hpf, %hpf, HA⟩
  imod mono_nat_own_update (γ := c.pf) (uint.nat (metaIdxOf Dn)) hpf.1 $$ Hpf with ⟨Hpf, #Hlb⟩
  imodintro
  isplitl [Hp Hph Hpf HA]
  · iexists γc, p, uint.nat (metaIdxOf Dn)
    iframe Hp Hph Hpf HA
    ipureintro; omega
  · iintro !>
    unfold srvOutKc
    iexact Hlb

/-- A pre-image's and boot data's index is 0. -/
theorem kbIdx0_pre [GoLocalContext] [go.Semantics] {D : Data} (h : bkPreImage D) : uint.nat (metaIdxOf D) = 0 := by
  rw [bkPreImage_metaIdxOf h]; rfl

theorem kbIdx0_boot [GoLocalContext] [go.Semantics] {D : Data} (h : bkBootData D) : uint.nat (metaIdxOf D) = 0 := by
  have h' : metaIdxOf D = W64 0 := h
  rw [h']; rfl

theorem kbBoot_of_pre [GoLocalContext] [go.Semantics] {D : Data} (h : bkPreImage D) : bkBootData D := bkPreImage_metaIdxOf h

/-- Boot data's born form (the lower bound at 0 is free). -/
theorem kbBorn_boot (c : SrvCKey) (D : Data) (h : bkBootData D) : ⊢ |==> kbBorn (GF := GF) c D := by
  unfold kbBorn
  imod monoNatLbOwn_0 (GF := GF) c.q with #H
  imodintro
  isplitr
  · iright; ipureintro; exact h
  · rw [kbIdx0_boot h]; iexact H

open Classical in
/-- (P15 option 2 + 3, E #92 7615977442) **`DataClF.KBstep` at the member's payload** (`kbStepI (kbRunK γrun c) (kbIC
c)`): the new pair is `(Dl, Dn)` when `S = Dn`, else `(Dn, S)`. Phase 0 takes only the pre-image disjunct (the others
carry the mark at 1, refuted by the authority at 0); phase 1 stays at boot data, or is born (1 → 2, on the payload's own
authority) at an image of a non-zero index; phase 2 stays born. The floor carries over (`idx Dn ≤ idx S`). -/
theorem kbRunK_step (γrun : GName) (c : SrvCKey) : ⊢ kbStepI (kbRunK (GF := GF) γrun c) (kbIC c) := by
  unfold kbStepI
  iintro !> %Dl %Dn %S HK #HI
  -- the certificate's pure part: the index bound and liveness, and whether `S` is boot data
  ihave %hIC : ⌜uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf S) ∧ (Robust.dbLive Dn → Robust.dbLive S)⌝ $$ [HI]
  · unfold kbIC srvICKc
    icases HI with (%h | ⟨-, %h⟩ | ⟨-, ⟨-, %h1, -⟩, %h2⟩)
    · ipureintro; exact ⟨Nat.le_of_eq (by rw [kbIdx0_pre h.1, kbIdx0_pre h.2.1]), h.2.2⟩
    · ipureintro; exact ⟨Nat.le_of_eq (by rw [kbIdx0_boot h.1, kbIdx0_boot h.2.1]), h.2.2⟩
    · ipureintro; exact ⟨h1, h2⟩
  unfold kbRunK
  icases HK with ⟨%γc, %p, %pf, Hp, Hph, Hpf, %hpf, HA⟩
  -- the new fallback is one of the old two
  have hDl' : (if S = Dn then Dl else Dn) = Dl ∨ (if S = Dn then Dl else Dn) = Dn := by
    by_cases h : S = Dn <;> simp [h]
  have hpf' : pf ≤ uint.nat (metaIdxOf (if S = Dn then Dl else Dn)) ∧ pf ≤ uint.nat (metaIdxOf S) := by
    rcases hDl' with h | h <;> rw [h] <;> omega
  -- the order of the new pair, from the old pair's (`S = Dn`) or the certificate's (`S ≠ Dn`)
  have hord : ∀ (_ : kbOrd Dl Dn), kbOrd (if S = Dn then Dl else Dn) S := by
    intro ho
    by_cases h : S = Dn
    · subst h; simp only [ite_true]; exact ho
    · simp only [h, ite_false]; exact hIC
  unfold kbArm
  icases HA with (%h0 | ⟨#Hk, (%h1 | ⟨%h2, Hbl, Hbn⟩)⟩)
  · -- phase 0: only the pre-image disjunct
    obtain ⟨rfl, hpl, hpn, hlv⟩ := h0
    ihave %hS : ⌜bkPreImage Dn ∧ bkPreImage S ∧ (Robust.dbLive Dn → Robust.dbLive S)⌝ $$ [Hph]
    · unfold kbIC
      icases HI with (%h | ⟨#Hlb, -⟩ | ⟨#Hlb, -⟩)
      · ipureintro; exact h
      · ihave %hv := monoNatLbOwn_valid c.ph 1 0 1 $$ Hph Hlb
        exfalso; omega
      · ihave %hv := monoNatLbOwn_valid c.ph 1 0 1 $$ Hph Hlb
        exfalso; omega
    imodintro
    iexists γc, 0, pf
    iframe Hp Hph Hpf
    isplitr; · ipureintro; exact hpf'
    ileft; ipureintro
    refine ⟨rfl, ?_, hS.2.1, ?_⟩
    · rcases hDl' with h | h <;> rw [h]
      · exact hpl
      · exact hpn
    · have := hord ⟨Nat.le_of_eq (by rw [kbIdx0_pre hpl, kbIdx0_pre hpn]), hlv⟩
      exact this.2
  · -- phase 1: boot data, or born at an image of a non-zero index
    obtain ⟨rfl, hbl, hbn, hlv⟩ := h1
    have hbl' : bkBootData (if S = Dn then Dl else Dn) := by
      rcases hDl' with h | h <;> rw [h]
      · exact hbl
      · exact hbn
    have hlv' : Robust.dbLive (if S = Dn then Dl else Dn) → Robust.dbLive S :=
      (hord ⟨Nat.le_of_eq (by rw [kbIdx0_boot hbl, kbIdx0_boot hbn]), hlv⟩).2
    by_cases hS0 : metaIdxOf S = W64 0
    · imodintro
      iexists γc, 1, pf
      iframe Hp Hph Hpf
      isplitr; · ipureintro; exact hpf'
      iright; iframe Hk; ileft; ipureintro
      exact ⟨rfl, hbl', hS0, hlv'⟩
    · -- the birth: `S` is an image (neither a pre-image nor boot data), its certificate `srvICKc`
      ihave HIm : iprop(□ bkImgAny (srvCKeyγ c) c.2.1 S ∗ monoNatLbOwn c.q (uint.nat (metaIdxOf S))) $$ []
      · unfold kbIC srvICKc
        icases HI with (%h | ⟨-, %h⟩ | ⟨-, ⟨#Hi, -, #Hq⟩, -⟩)
        · exfalso; exact hS0 (bkPreImage_metaIdxOf h.2.1)
        · exfalso; exact hS0 h.2.1
        · iframe Hi Hq
      icases HIm with ⟨#Hi, #Hq⟩
      imod mono_nat_own_update (γ := c.ph) 2 (by omega) $$ Hph with ⟨Hph, -⟩
      imod kbBorn_boot c _ hbl' with Hbl
      imodintro
      iexists γc, 2, pf
      iframe Hp Hph Hpf
      isplitr; · ipureintro; exact hpf'
      iright; iframe Hk; iright
      isplitr [Hbl]
      · ipureintro
        refine ⟨rfl, ?_, fun _ => dbLive_of_metaIdxOf hS0⟩
        rw [kbIdx0_boot hbl']; exact Nat.zero_le _
      iframe Hbl
      unfold kbBorn
      iframe Hq
      ileft; iexact Hi
  · -- phase 2: born, `S` born by the certificate
    obtain ⟨rfl, ho⟩ := h2
    ihave HbS : iprop(|==> kbBorn c S) $$ []
    · unfold kbIC srvICKc
      icases HI with (%h | ⟨-, %h⟩ | ⟨-, ⟨#Hi, -, #Hq⟩, -⟩)
      · iapply kbBorn_boot c S (kbBoot_of_pre h.2.1)
      · iapply kbBorn_boot c S h.2.1
      · imodintro; unfold kbBorn; iframe Hq; ileft; iexact Hi
    imod HbS with HbS
    imodintro
    iexists γc, 2, pf
    iframe Hp Hph Hpf
    isplitr; · ipureintro; exact hpf'
    iright; iframe Hk; iright
    isplitr [Hbl Hbn HbS]
    · ipureintro; exact ⟨rfl, hord ho⟩
    iframe HbS
    rcases hDl' with h | h <;> rw [h]
    · iexact Hbl
    · iexact Hbn

/-- (#92 D28 (1), KBrekey, E #92 7610760576; P15 option 2 + 3) **Re-keying before `wal.Create`'s shot**: the two halves
of the pin agree on the run's `γc`, unshot, which leaves the old payload's pre-image arm; the payload is made at `c`'s
fresh authorities (phase 0, floor 0), the old key's authorities dropped. -/
theorem kbRun_rekeyN (γrun : GName) (c : SrvCKey) (D : Data) :
    kbRunC (GF := GF) γrun D D ∗ kbRunNone γrun ∗ kbPk c ⊢ |==> (kbRunK γrun c D D ∗ kbRunNone γrun) := by
  unfold kbRunC kbRunNone kbPk
  iintro ⟨HK, ⟨%γc', Hp2, Hc⟩, Hph, Hpf⟩
  iunfold kbRunK at HK
  icases HK with ⟨%c0, %γc, %p, %pf, Hp1, -, -, -, HA⟩
  ihave %he := ghostVar_agree γrun _ _ _ _ $$ Hp1 Hp2
  subst he
  icases kbArm_unshot γc c0 p D D $$ [HA Hc] with ⟨%h, Hc⟩
  · iframe HA Hc
  imodintro
  isplitl [Hp1 Hph Hpf]
  · unfold kbRunK kbArm
    iexists γc, 0, 0
    iframe Hp1 Hph Hpf
    isplitr; · ipureintro; omega
    ileft; ipureintro; exact ⟨rfl, h.2.1, h.2.1, id⟩
  · iexists γc
    iframe Hp2 Hc

/-- (#92 S3, E OK 7615536705; P15 option 2 + 3) **Re-keying a restart's carried payload from the image certificate**
at the key `c = ((γr.cl, γr.boot), ρ, q, p, ph)`: the old payload's run `γc` is shot (its pre-image arm is refuted, an
image is not a pre-image, `bkImgAny_not_fresh`), kept with the pin's half; the payload is born at `c` from the
certificate `bkImgAny γr ρ D` (it reads raft's cluster and boot log only) and the stored index's lower bound at `q`, with
the key's fresh floor authority at `p` (at `0`) and phase authority at `ph` (0 → 2); the old key's authorities dropped. -/
theorem kbRun_rekeyF (γrun : GName) (γr : SrvRaft) (ρ : ReqNames) (q p ph : GName) (D : Data) :
    kbRunC (GF := GF) γrun D D ∗ □ bkImgAny γr ρ D ∗ monoNatLbOwn q (uint.nat (metaIdxOf D)) ∗
      monoNatAuthOwn p 1 0 ∗ monoNatAuthOwn ph 1 0 ⊢ |==> kbRunK γrun ((γr.cl, γr.boot), ρ, q, p, ph) D D := by
  unfold kbRunC
  iintro ⟨HK, #Hi, #Hq, Hpf, Hph⟩
  iunfold kbRunK at HK
  icases HK with ⟨%c0, %γc, %p0, %pf0, Hp, -, -, -, HA⟩
  iunfold kbArm at HA
  icases HA with (%h0 | ⟨#Hk, -⟩)
  · iexfalso
    iapply (bkImgAny_not_fresh (GF := GF) (hG := hG) (sem := sem) γr ρ D h0.2.1) $$ Hi
  ihave #Hl' : iprop(bkImgAny (srvCKeyγ ((γr.cl, γr.boot), ρ, q, p, ph)) ρ D) $$ []
  · iExactEq Hi; unfold srvCKeyγ bkImgAny bkImg; rfl
  imod mono_nat_own_update (GF := GF) (γ := ph) 2 (by omega) $$ Hph with ⟨Hph, -⟩
  imodintro
  unfold kbRunK kbArm kbBorn
  iexists γc, 2, 0
  iframe Hp Hph Hpf
  isplitr; · ipureintro; omega
  iright; iframe Hk; iright
  isplitr; · ipureintro; exact ⟨rfl, kbOrd_refl D⟩
  isplitr
  · iframe Hq; ileft; iexact Hl'
  · iframe Hq; ileft; iexact Hl'

/-- **The member's data client family** (`DataClF`, hKBnone (C′); P15 option 2 + 3): the payload `kbRunC` (at some key,
`kbRunK`) and the witnesses `kbRunNone`, `kbRunShot`, `kbRunOwn` at a lineage `γrun`, the index `metaIdxOf`, the
pre-`wal.Create` class `bkPreImage`, the keyed certificate `kbIC` and output `srvOutKc`, the key's fresh authorities
`kbPk`; the image certificate and the unkeyed open's certificate and output are the caller's. Every field proved:
S0's satisfiability witness of the family's laws. -/
def kbRunClF (imgC : w64 → Data → IProp GF) (hImgT : ∀ i D, Timeless (imgC i D)) (IC : Data → Data → IProp GF)
    (Out : Data → IProp GF) : etcd_dist.Robust.DataClF GF where
  KBc := kbRunC
  imgC := imgC
  idx := fun D => uint.nat (metaIdxOf D)
  hKBt := fun γ Dl Dc => kbRunC_timeless γ Dl Dc
  hImgT := hImgT
  KBat := fun γ Dl Dc D hD => kbRunC_at γ Dl Dc D hD
  C := ⟨bkPreImage⟩
  IC := IC
  Out := Out
  KBord := fun γ Dl Dc => kbRunC_KBord γ Dl Dc
  KBnone := kbRunNone
  KBpre := fun γ D => kbRun_KBpre γ D
  KBshot := kbRunShot
  KBown := kbRunOwn
  hKOt := fun γ => by unfold kbRunOwn; infer_instance
  hKNt := fun γ => by unfold kbRunNone; infer_instance
  hKSt := fun γ => by unfold kbRunShot; infer_instance
  KBdrop := fun γ Dl Dc => kbRun_drop γ Dl Dc
  KBreset := fun γ => Iris.BI.wand_entails (kbRun_resetO γ)
  -- (#92 KBshoot) `wal.Create`'s shot at any key (the payload reads only that `γc` is shot)
  KBshoot := fun γ => Iris.BI.wand_entails (kbRun_shoot γ default)
  KBalloc := kbRun_allocO
  -- (#92 D28 (1)) keyed by the run's certificate names
  Key := SrvCKey
  KBk := kbRunK
  hKBkt := fun γ c Dl Dc => kbRunK_timeless γ c Dl Dc
  KBk_c := fun γ c Dl Dc => kbRunK_c γ c Dl Dc
  KBc_k := fun γ Dl Dc => kbRunC_k γ Dl Dc
  KBkat := fun γ c Dl Dc D hD => kbRunK_at γ c Dl Dc D hD
  -- (#92 D28 (1) C2; P15) the key of a run: raft's cluster and boot log, the image's writer, the two floors, the phase
  keyOf := fun γ ρ q p ph => ((γ.cl, γ.boot), ρ, q, p, ph)
  ICk := kbIC
  Outk := srvOutKc
  -- (#92 S3) the image certificate: the image map at raft's names and the image's writer
  Img := bkImgAny
  hImgP := fun γ ρ D => inferInstance
  -- (P15 option 2 + 3) the key's fresh authorities
  Pk := kbPk
  hPkt := fun c => by unfold kbPk; infer_instance
  KBkexcl := fun γ c D => kbRunK_excl γ c D
  -- (#92 KBrekey, E #92 7610760576) before birth (`kbRun_rekeyN`); (#92 S3) at a restart's first open, from the image
  -- certificate (`kbRun_rekeyF`)
  KBrekeyN := fun γ c D => kbRun_rekeyN γ c D
  KBrekeyF := fun γ γr ρ q p ph D => kbRun_rekeyF γ γr ρ q p ph D
  -- (#92 P15 KBsync) the run's resync at its key
  KBsync := fun γ c => kbRunK_sync γ c
  -- (P15 option 2 + 3) the fresh payload, the step, the output's bound
  KBfresh := fun γ c => kbRun_fresh γ c
  KBstep := fun γ c => kbRunK_step γ c
  KBout := fun γ c Dl Dc D => kbRunK_out γ c Dl Dc D

/-- (#92 F14, E OK 7618348864) **`DataClF.PkOf.law` at M5's client**: `kbPk` at the run's key is its phase and persisted
floor authorities. -/
theorem kbRunClF_PkOf (imgC : w64 → Data → IProp GF) (hImgT : ∀ i D, Timeless (imgC i D))
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF) :
    etcd_dist.Robust.DataClF.PkOf.law (kbRunClF imgC hImgT IC Out) := by
  intro γr ρ q p ph
  show _ ⊢ kbPk ((γr.cl, γr.boot), ρ, q, p, ph)
  unfold kbPk
  iintro ⟨Hp, Hph⟩
  iframe Hp Hph

end kbrun

end bkImage
end EtcdGrove
end Perennial
