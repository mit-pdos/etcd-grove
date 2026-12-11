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
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The member's `.none` witness** (`DataCl.KBnone`): the pin's half at the current run's `γc`, unshot. -/
def kbRunNone (γrun : GName) : IProp GF :=
  iprop(∃ γc : GName, ghostVar γrun (1 : Qp).half γc ∗ dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT))

/-- **The member's payload** (`DataCl.KBc`): the pin's other half at the current run `k`, and `srvKBF k`. -/
def kbRunC (γrun : GName) (Dl Dc : Data) : IProp GF :=
  iprop(∃ k : SrvKN GF, ghostVar γrun (1 : Qp).half k.γc ∗ srvKBF k Dl Dc)

/-- **The shot side** (after `wal.Create`'s end): the pin's half at a shot `γc`. -/
def kbRunShot (γrun : GName) : IProp GF :=
  iprop(∃ (γc : GName) (key : SrvOpenKeyT), ghostVar γrun (1 : Qp).half γc ∗
    dghostVar γc DFrac.discard (some key))

/-- **`DataCl.KBpre` at the member-wide witness** (`C := ⟨bkPreImage⟩`): the two halves of the pin agree on the run's
`γc`, so the witness is `srvKBF_KBpre`'s unshot `γc`. -/
theorem kbRun_KBpre (γrun : GName) (D : Data) :
    kbRunC (GF := GF) γrun D D ∗ kbRunNone γrun ⊢ ⌜bkPreImage D⌝ := by
  unfold kbRunC kbRunNone
  iintro ⟨⟨%k, Hp1, HK⟩, ⟨%γc, Hp2, Hc⟩⟩
  ihave %he := ghostVar_agree γrun _ _ _ _ $$ Hp1 Hp2
  subst he
  iapply srvKBF_KBpre k D
  iframe HK Hc

/-- **`DataCl.KBat` at the member's payload** (`srvKBF_at`). -/
theorem kbRunC_at (γrun : GName) (Dl Dc D : Data) (hD : D = Dl ∨ D = Dc) :
    kbRunC (GF := GF) γrun Dl Dc ⊢ kbRunC γrun D D := by
  unfold kbRunC
  iintro ⟨%k, Hp, HK⟩
  iexists k
  iframe Hp
  iapply srvKBF_at k Dl Dc D hD $$ HK

/-- **`DataCl.KBord` at the member's payload** (`srvKBF_KBord`, `idx := uint.nat ∘ metaIdxOf`). -/
theorem kbRunC_KBord (γrun : GName) (Dl Dc : Data) :
    kbRunC (GF := GF) γrun Dl Dc ⊢ ⌜(fun D => uint.nat (metaIdxOf D)) Dl ≤ (fun D => uint.nat (metaIdxOf D)) Dc ∧
      (Robust.dbLive Dl → Robust.dbLive Dc)⌝ := by
  unfold kbRunC
  iintro ⟨%k, -, HK⟩
  iapply srvKBF_KBordCl k Dl Dc $$ HK

/-- **The payload from its run** (the owner's half at the run's `γc`). -/
theorem kbRunC_intro (γrun : GName) (k : SrvKN GF) (Dl Dc : Data) :
    ghostVar (GF := GF) γrun (1 : Qp).half k.γc ∗ srvKBF k Dl Dc ⊢ kbRunC γrun Dl Dc := by
  unfold kbRunC
  iintro ⟨Hp, HK⟩
  iexists k
  iframe Hp HK

/-- **The allocation** (a member's first start): a fresh pin at a fresh `γc`, unshot; the witness, and the owner's
half (the payload's, which the boot puts into `kbRunC` at the run whose `γc` this is). -/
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

/-- **The reset** (`removeBackendDurably`, then `Discard`: bootstrap.go:93-96): at a durably removed backend (the
payload at `∅`), the payload's half and the shot side re-point the pin to a fresh `γc`, unshot: the witness comes back,
with the owner's half at the new `γc` (for the next run's payload, `kbRunC_intro`). -/
theorem kbRun_reset (γrun : GName) :
    ⊢ kbRunC (GF := GF) γrun ∅ ∅ -∗ kbRunShot γrun ==∗
      ∃ γc' : GName, kbRunNone γrun ∗ ghostVar γrun (1 : Qp).half γc' := by
  unfold kbRunC kbRunShot kbRunNone
  iintro ⟨%k, Hp1, -⟩ ⟨%γc, %key, Hp2, -⟩
  imod (dghostVar_alloc (GF := GF) (none : Option SrvOpenKeyT)) with ⟨%γc', Hc⟩
  imod (ghostVar_update_halves (GF := GF) γc' γrun k.γc γc) $$ Hp1 Hp2 with ⟨Hp1, Hp2⟩
  imodintro
  iexists γc'
  isplitl [Hp1 Hc]
  · iexists γc'
    iframe Hp1 Hc
  · iframe Hp2

/-- **The owner's side** (`DataClF.KBown`): the pin's other half at the current run's `γc`, for the next run's payload
(`kbRunC_intro`). -/
def kbRunOwn (γrun : GName) : IProp GF := iprop(∃ γc : GName, ghostVar γrun (1 : Qp).half γc)

/-- (local: `crashK.bkImgAny_timeless` is not imported here) -/
instance kbRun_bkImgAny_timeless (γ : SrvRaft) (ρ : ReqNames) (D : Data) : Timeless (bkImgAny (GF := GF) γ ρ D) := by
  unfold bkImgAny bkImg confRowW; infer_instance

instance kbRunC_timeless (γrun : GName) (Dl Dc : Data) : Timeless (kbRunC (GF := GF) γrun Dl Dc) := by
  unfold kbRunC srvKBF srvKB bkPayload; infer_instance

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

/-- **The payload dropped keeps the owner's half** (`DataCl.KBdrop`). -/
theorem kbRun_drop (γrun : GName) (Dl Dc : Data) : kbRunC (GF := GF) γrun Dl Dc ⊢ kbRunOwn γrun := by
  unfold kbRunC kbRunOwn
  iintro ⟨%k, Hp, -⟩
  iexists k.γc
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

/-- (#92 D28 (1); C2, E #92 7612904163) **A run's certificate names**: the cluster and boot log of raft's names (all the
image map `bkImgAny` reads of them: not the registry `reg`, which a restart allocates after its data store), the request
names, the stored index's lower bounds `γq` and the persisted-index floor `γpf` (what `srvICK`, `srvOutK` and `srvKB`'s
bounds are written in). -/
abbrev SrvCKey : Type 1 := (Cluster × List EntryM) × ReqNames × GName × GName

/-- (#92 D28 (1)) the run's names of `k` -/
abbrev srvCKeyOf (k : SrvKN GF) : SrvCKey := ((k.γ.cl, k.γ.boot), k.ρo, k.γq, k.γpf)

/-- (#92 D28 (1)) `k` with its certificate names at `c` (the other names kept; raft's names but their cluster and boot
log) -/
abbrev srvKNAt (k : SrvKN GF) (c : SrvCKey) : SrvKN GF :=
  { k with γ := { k.γ with cl := c.1.1, boot := c.1.2 }, ρo := c.2.1, γq := c.2.2.1, γpf := c.2.2.2 }

/-- (#92 D28 (1) C2) raft's names a key's image map is read at (only their cluster and boot log matter) -/
abbrev srvCKeyγ (c : SrvCKey) : SrvRaft := { c.2.1.rd.raft.raft with cl := c.1.1, boot := c.1.2 }

theorem srvCKeyOf_at (k : SrvKN GF) (c : SrvCKey) : srvCKeyOf (srvKNAt k c) = c := rfl

/-- (#92 D28 (1)) **The member's payload at the run's names `c`**. -/
def kbRunK (γrun : GName) (c : SrvCKey) (Dl Dc : Data) : IProp GF :=
  iprop(∃ k : SrvKN GF, ⌜srvCKeyOf k = c⌝ ∗ ghostVar γrun (1 : Qp).half k.γc ∗ srvKBF k Dl Dc)

instance kbRunK_timeless (γrun : GName) (c : SrvCKey) (Dl Dc : Data) : Timeless (kbRunK (GF := GF) γrun c Dl Dc) := by
  unfold kbRunK srvKBF srvKB bkPayload; infer_instance

theorem kbRunK_c (γrun : GName) (c : SrvCKey) (Dl Dc : Data) : kbRunK (GF := GF) γrun c Dl Dc ⊢ kbRunC γrun Dl Dc := by
  unfold kbRunK kbRunC
  iintro ⟨%k, -, Hp, HK⟩
  iexists k
  iframe Hp HK

/-- (#92 D28 (1) (k2b)) **`DataClF.KBkat` at the member's payload** (`srvKBF_at`, at the run's names kept). -/
theorem kbRunK_at (γrun : GName) (c : SrvCKey) (Dl Dc D : Data) (hD : D = Dl ∨ D = Dc) :
    kbRunK (GF := GF) γrun c Dl Dc ⊢ kbRunK γrun c D D := by
  unfold kbRunK
  iintro ⟨%k, %hk, Hp, HK⟩
  iexists k
  isplitr
  · ipureintro; exact hk
  iframe Hp
  iapply srvKBF_at k Dl Dc D hD $$ HK

theorem kbRunC_k (γrun : GName) (Dl Dc : Data) : kbRunC (GF := GF) γrun Dl Dc ⊢ ∃ c, kbRunK γrun c Dl Dc := by
  unfold kbRunK kbRunC
  iintro ⟨%k, Hp, HK⟩
  iexists srvCKeyOf k, k
  iframe Hp HK
  ipureintro; rfl

/-- (#92 D28 (1)) **The commit certificate at names `c`** (`srvICKF` at `c`'s fields). -/
def srvICKc (c : SrvCKey) (Dn S : Data) : IProp GF :=
  iprop((□ bkImgAny (srvCKeyγ c) c.2.1 S ∗ ⌜uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf S)⌝ ∗
    monoNatLbOwn c.2.2.1 (uint.nat (metaIdxOf S))) ∗ ⌜Robust.dbLive Dn → Robust.dbLive S⌝)

theorem srvICKc_eq (k : SrvKN GF) : srvICKc (srvCKeyOf k) = srvICKF k := by
  funext Dn S; unfold srvICKc srvICKF srvICK srvCKeyOf srvCKeyγ bkImgAny bkImg; rfl

/-- (#92 D28 (1)) **The sync output at names `c`** (`srvOutK` at `c`'s floor). -/
def srvOutKc (c : SrvCKey) (D : Data) : IProp GF := monoNatLbOwn c.2.2.2 (uint.nat (metaIdxOf D))

theorem srvOutKc_eq (k : SrvKN GF) : srvOutKc (srvCKeyOf k) = srvOutK k := by
  funext D; unfold srvOutKc srvOutK srvCKeyOf; rfl

/-- `srvKB` reads no name but the certificate names, the counters' and the snapshot's: `γc`'s override keeps it. -/
theorem srvKB_withC (k : SrvKN GF) (γc : GName) (Dl Dn : Data) : srvKB { k with γc := γc } Dl Dn = srvKB k Dl Dn := rfl

theorem srvKB_withC_ent (k : SrvKN GF) (γc : GName) (Dl Dn : Data) : srvKB k Dl Dn ⊢ srvKB { k with γc := γc } Dl Dn := by
  show srvKB k Dl Dn ⊢ srvKB k Dl Dn
  exact .rfl

/-- The boot window's arms read only `γi`, `γc`: the certificate names' override keeps them. -/
theorem srvKBF_boot_at (k : SrvKN GF) (c : SrvCKey) (Dl Dn : Data) :
    dghostVar k.γi (DFrac.own (1 : Qp).half) false ∗
      (⌜bkPreImage Dl ∧ bkPreImage Dn ∧ (Robust.dbLive Dl → Robust.dbLive Dn)⌝ ∨
        (∃ key : SrvOpenKeyT, dghostVar k.γc DFrac.discard (some key)) ∗
          ⌜bkBootData Dl ∧ bkBootData Dn ∧ (Robust.dbLive Dl → Robust.dbLive Dn)⌝) ⊢
    srvKBF (srvKNAt k c) Dl Dn := by
  unfold srvKBF srvKNAt
  iintro H
  iright
  iexact H

/-- (#92 D28 (1), KBrekey, pre-birth arm; E #92 7610760576) **Re-keying before `wal.Create`'s shot**: the two halves of
the pin agree on the run's `γc`, unshot, which refutes the image arm and the boot data arm (both hold `γc` shot); the
pre-image arm is re-keyed at `c` (`srvKNAt`: the arm reads `γi` only). No update, no resource. -/
theorem kbRun_rekeyN (γrun : GName) (c : SrvCKey) (D : Data) :
    kbRunC (GF := GF) γrun D D ∗ kbRunNone γrun ⊢ |==> (kbRunK γrun c D D ∗ kbRunNone γrun) := by
  unfold kbRunC kbRunNone kbRunK
  iintro ⟨⟨%k, Hp1, HK⟩, ⟨%γc, Hp2, Hc⟩⟩
  ihave %he := ghostVar_agree γrun _ _ _ _ $$ Hp1 Hp2
  subst he
  iunfold srvKBF at HK
  icases HK with (⟨⟨%key, #Hk⟩, -⟩ | ⟨Hi, (%hp | ⟨⟨%key, #Hk⟩, -⟩)⟩)
  · ihave %he := dghostVar_agree k.γc _ _ _ _ $$ Hc Hk
    cases he
  · imodintro
    isplitl [Hp1 Hi]
    · iexists srvKNAt k c
      isplitr
      · ipureintro; exact srvCKeyOf_at k c
      isplitl [Hp1]
      · iexact Hp1
      iapply srvKBF_boot_at k c D D
      iframe Hi
      ileft; ipureintro; exact hp
    · iexists k.γc
      iframe Hp2 Hc
  · ihave %he := dghostVar_agree k.γc _ _ _ _ $$ Hc Hk
    cases he

/-- (#92 S3, E OK 7615536705) **Re-keying a restart's carried payload from the image certificate**: the image arm moves
to the new key's names (`srvKNAt k c`, `c = ((γr.cl, γr.boot), ρ, q, p)`): the payload's images from the certificate
`bkImgAny γr ρ D` (it reads raft's cluster and boot log only), the stored index's lower bounds at `q`, the persisted-index
floor's authority at `p` at `0`; the snapshot counter's and the durable floor's authorities (`γm`, `γf`) and the pin's
half at the run's shot `γc` kept. The boot window's arms are re-keyed as before birth (`srvKNAt`: they read `γi`, `γc`
only), the inputs dropped. -/
theorem kbRun_rekeyF (γrun : GName) (γr : SrvRaft) (ρ : ReqNames) (q p : GName) (D : Data) :
    kbRunC (GF := GF) γrun D D ∗ □ bkImgAny γr ρ D ∗ monoNatLbOwn q (uint.nat (metaIdxOf D)) ∗
      monoNatAuthOwn p 1 0 ⊢ |==> kbRunK γrun ((γr.cl, γr.boot), ρ, q, p) D D := by
  unfold kbRunC kbRunK
  iintro ⟨⟨%k, Hp, HK⟩, #Hi, #Hq, Hpf⟩
  iunfold srvKBF at HK
  icases HK with (⟨#Hk, HB, %ho⟩ | ⟨Hi0, Hb⟩)
  · imodintro
    iexists srvKNAt k ((γr.cl, γr.boot), ρ, q, p)
    isplitr
    · ipureintro; exact srvCKeyOf_at k _
    isplitl [Hp]
    · iexact Hp
    unfold srvKBF
    ileft
    isplitr
    · iexact Hk
    isplitl [HB Hpf]
    · iunfold srvKB
      iunfold srvKB at HB
      icases HB with ⟨-, Hm, Hf, -, -⟩
      isplitr
      · iunfold bkPayload
        isplitr
        · imodintro; iExactEq Hi; unfold bkImgAny bkImg; rfl
        imodintro; iExactEq Hi; unfold bkImgAny bkImg; rfl
      isplitl [Hm]
      · iexact Hm
      isplitl [Hf]
      · iexact Hf
      isplitr
      · isplitr
        · iexact Hq
        iexact Hq
      iexists 0
      iframe Hpf
      ipureintro; omega
    ipureintro; exact ho
  · imodintro
    iexists srvKNAt k ((γr.cl, γr.boot), ρ, q, p)
    isplitr
    · ipureintro; exact srvCKeyOf_at k _
    isplitl [Hp]
    · iexact Hp
    iapply srvKBF_boot_at k _ D D
    iframe Hi0 Hb

/-- **The member's data client family** (`DataClF`, hKBnone (C′)): the payload `kbRunC` and the witnesses `kbRunNone`,
`kbRunShot`, `kbRunOwn` at a lineage `γrun`, the index `metaIdxOf`, the pre-`wal.Create` class `bkPreImage`; the image
certificate and the open's certificate and output are the caller's. Every field proved: S0's satisfiability witness of
the family's laws (`KBpre`, `KBreset`, `KBshoot`, `KBalloc`). -/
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
  -- (#92 KBshoot) `wal.Create`'s shot at any key (the payload's image arm reads only that `γc` is shot)
  KBshoot := fun γ => Iris.BI.wand_entails (kbRun_shoot γ default)
  KBalloc := kbRun_allocO
  -- (#92 D28 (1)) keyed by the run's certificate names
  Key := SrvCKey
  KBk := kbRunK
  hKBkt := fun γ c Dl Dc => kbRunK_timeless γ c Dl Dc
  KBk_c := fun γ c Dl Dc => kbRunK_c γ c Dl Dc
  KBc_k := fun γ Dl Dc => kbRunC_k γ Dl Dc
  KBkat := fun γ c Dl Dc D hD => kbRunK_at γ c Dl Dc D hD
  -- (#92 D28 (1) C2) the key of a run: raft's cluster and boot log, the image's writer, the two floors
  keyOf := fun γ ρ q p => ((γ.cl, γ.boot), ρ, q, p)
  ICk := srvICKc
  Outk := srvOutKc
  -- (#92 S3) the image certificate: the image map at raft's names and the image's writer
  Img := bkImgAny
  hImgP := fun γ ρ D => inferInstance
  -- (#92 KBrekey, E #92 7610760576) before birth (`kbRun_rekeyN`); (#92 S3) at a restart's first open, from the image
  -- certificate (`kbRun_rekeyF`)
  KBrekeyN := fun γ c D => kbRun_rekeyN γ c D
  KBrekeyF := fun γ γr ρ q p D => kbRun_rekeyF γ γr ρ q p D

end kbrun

end bkImage
end EtcdGrove
end Perennial
