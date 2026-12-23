/- Lean-first (no Rocq counterpart).

**D10/D11's image row: a durable backend's image certificate `dbCert`** (I-B, I-L, I-CU, I-S; ledger 2026-12-11,
"D10/D11 image row widened: `dbCert`", its `dsRt` amendment and the `WDOk` entry). What the restart contract reads back
from a backend's data `D` (`srvCrashImageAt`'s rows, `InvCrashImage.lean`; `bootstrap.go:782-842` at the pin
`8b012706e4ed`): the network's image certificate at the stored index (`srvImageOn`), the membership row
(`confAt`/`confRowW`) and the raft-term row `dsRt`.

* `dsRt cl r D`: the stored index is 0, or the raft-term key `(metaIdx D, rt)` is certified (`srvRtCert`; what
  `catchUpWithBackend` reads when the backend is ahead of the WAL, `bootstrap.go:785-802`), or `D` came from a snapshot
  renamed at the provenance `r` K1's `WDOk` carries (`r = some (metaIdx D)`: the WAL's durable commit is at least the
  index, so `catchUpWithBackend` returns at `:785`; I-S, D13/D14).
* `dbCertS γ r D`: the three rows, persistent (a born store's durable data, `RestDB`, `dataRunB`).
* `bootWin D`, `dbCert γ r D` (ledger 2026-12-12, c8397ab880, a673a8a6f3): a commit point's certificate, `dbCertS`
  with its image row `srvImageOn ∨ ⌜bootWin D⌝` (the first start's boot window at stored index 0).
* `dbCert_gen`: the certificate is the same at every generation (the backend crosses the crash with it): `srvImageOn`
  by `srvImageM_gen`, the rest global ghost state and pure facts.

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CIPair
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootWin

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI go_etcd_io.raft.v3

section pin
variable [GooseExts]

/-- **The KV names an image certificate is pinned at** (`srvImageOn`'s `∃ γk`): the start's claim number, alarm
chain, empty start log and the cluster's lease-time mode. Every `KVNames` a server builds satisfies it (I-CU: a
restart keeps the cluster's names; `kvClaim`'s docstring); what the KV model of a committed prefix reads of the
names (`kvFold`, `crevOf`, `imageRestAtOn`: the fields below and nothing else). -/
def kvPin (γ : SrvRaft) (γk : KVNames) : Prop :=
  γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧ γk.lt.mt = γ.mt

theorem kvPin_fold {γ : SrvRaft} {γk γk' : KVNames} (h : kvPin γ γk) (h' : kvPin γ γk') (L : List EntryModel) :
    kvFold γk L = kvFold γk' L := by
  obtain ⟨a, b, c, -⟩ := h; obtain ⟨a', b', c', -⟩ := h'
  unfold kvFold; rw [a, b, c, a', b', c']

theorem kvPin_model {γ : SrvRaft} {γk γk' : KVNames} (h : kvPin γ γk) (h' : kvPin γ γk') (L : List EntryModel) :
    kvModel γk L = kvModel γk' L := by
  unfold kvModel; rw [kvPin_fold h h']

theorem kvPin_leases {γ : SrvRaft} {γk γk' : KVNames} (h : kvPin γ γk) (h' : kvPin γ γk') (L : List EntryModel) :
    kvLeases γk L = kvLeases γk' L := by
  unfold kvLeases; rw [kvPin_fold h h']

theorem kvPin_auth {γ : SrvRaft} {γk γk' : KVNames} (h : kvPin γ γk) (h' : kvPin γ γk') (L : List EntryModel) :
    kvAuth γk L = kvAuth γk' L := by
  unfold kvAuth; rw [kvPin_fold h h']

theorem kvPin_claim {γ : SrvRaft} {γk γk' : KVNames} (h : kvPin γ γk) (h' : kvPin γ γk') (L : List EntryModel) :
    kvClaim γk L = kvClaim γk' L := by
  unfold kvClaim; rw [h.1, h'.1]

theorem kvPin_crev {γ : SrvRaft} {γk γk' : KVNames} (h : kvPin γ γk) (h' : kvPin γ γk') (L : List EntryModel) :
    crevOf γk L = crevOf γk' L := by
  unfold crevOf; rw [h.1, h.2.1, h'.1, h'.2.1]

theorem kvPin_imageRestAtOn {γ : SrvRaft} {γk γk' : KVNames} (h : kvPin γ γk) (h' : kvPin γ γk')
    (bootLog : List EntryM) (i : w64) (L A : List EntryModel) (D : backend.Data) :
    imageRestAtOn γk bootLog i L A D ↔ imageRestAtOn γk' bootLog i L A D := by
  unfold imageRestAtOn
  rw [kvPin_leases h h', kvPin_auth h h', h.1, h'.1, h.2.2.2, h'.2.2.2]

/-- (ledger 2026-12-12, c8397ab880 as corrected by a673a8a6f3) **A backend inside the first start's boot window**
(I-B, I-F): stored index 0 (the hooks write `0` at every commit, `cindex.go:140-150`), no lease-primary claim and no
compaction record in `Meta` (written only by the apply thread and compaction), every rest bucket absent, empty or as
its creator leaves it (`bootBkOk`; `bootstrap.go:342`, `:588`, `server.go:358-402`), and the `Key` bucket absent or
empty (`mvcc.New`, `kvstore.go:122-125`). -/
def bootWin (D : backend.Data) : Prop :=
  metaIdx D = W64 0 ∧
  backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
    go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = none ∧
  backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.schedKeyBytes = none ∧
  backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.finKeyBytes = none ∧
  (∀ n ∈ mvcc.restBuckets, bootBkOk n (D.lookup n)) ∧
  (D.lookup mvcc.keyName = none ∨ D.lookup mvcc.keyName = some ∅) ∧
  metaIs D (W64 0, W64 0) ∧
  -- (#102 item 11 stage 2, 2026-12-22) the stored storage version's bound (`dbImage`'s row)
  mvcc.svKeyOk D

/-- (ledger 2026-12-12, "At rest, the data directory is indexed by the WAL", a2f99606a30) **No `Save` of the WAL `w`
wrote a record** (I-F; K1's class of `w`: absent or blank, `Unsaved`'s answer, `unsaved.go:36-94`): recovery from `w`
discards the backend (`bootstrap.go:89-94`). -/
def noRecord (w : Perennial.EtcdGrove.Robust.WalAbs) : Prop := Skel.Model.hist (walOf w) = []

/-- A crash keeps no record that did not exist (`walAbsCrash`: a prefix survives). -/
theorem noRecord_crash {w w' : Perennial.EtcdGrove.Robust.WalAbs} (hc : Perennial.EtcdGrove.Robust.walAbsCrash w w')
    (h : noRecord w) : noRecord w' := by
  unfold noRecord at h ⊢
  rw [walOf_hist_nil] at h ⊢
  rcases h with rfl | ⟨md, m, rfl⟩
  · cases hc; exact .inl rfl
  · obtain ⟨j, -, hj, rfl⟩ := hc
    exact .inr ⟨md, j, by simp⟩

end pin

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (F3+F4, amended by route (a) and `WDOk`; ledger 2026-12-11) **The raft-term row of a backend's data** (I-B, I-S;
`bootstrap.go:782-802` at `8b012706e4ed`): the stored index is 0 (`catchUpWithBackend` returns), or the raft-term key
holds `(metaIdx D, rt)` with `rt ≠ 0` certified for the index (`srvRtCert`: what Go reads, `:791-802`, when the
backend is ahead of the WAL), or `D` is the image renamed at the provenance `r` (`WDOk`'s: the WAL's durable commit is
at least `metaIdx D`, so Go returns at `:785` without reading the key; D13's `wal.go:1122-1130`, D14's `notifyc`). -/
def dsRt (cl : Cluster) (r : Option Nat) (D : backend.Data) : IProp GF :=
  iprop(⌜metaIdx D = W64 0⌝ ∨
    (∃ rt : w64, ⌜rt ≠ W64 0 ∧ metaRaftTermOf D = some (metaIdx D, rt)⌝ ∗ □ srvRtCert cl (metaIdx D) rt) ∨
    ⌜r = some (uint.nat (metaIdx D))⌝)

instance dsRt_persistent (cl : Cluster) (r : Option Nat) (D : backend.Data) :
    Persistent (dsRt (GF := GF) cl r D) := by
  unfold dsRt; infer_instance

/-- (M2; ledger 2026-12-11, "D10/D11 image row widened: `dbCert`") **A durable backend's image certificate** (I-B, I-L,
I-CU; persistent): what the restart contract reads back from the backend `D` (`srvCrashImageAt`'s rows,
`InvCrashImage.lean`; `bootstrap.go:782-842`): the network's image certificate at its stored index (`srvImageOn`:
`srvRLogLb` of a committed prefix `A`, `mvccImage D (kvModel A)`, the rest buckets, the stored pair a committed entry
`srvCIPair`), the membership row (`confAt`/`confRowW`), and the raft-term row `dsRt` at the provenance `r`. -/
def dbCertS (γ : SrvRaft) (r : Option Nat) (D : backend.Data) : IProp GF :=
  iprop(srvImageOn γ (metaIdx D) D ∗
    (∃ m : Membership, confAt γ.cl (uint.nat (metaIdx D)) m ∗ confRowW γ.cl (metaIdx D) D m) ∗
    dsRt γ.cl r D)

/-- (ledger 2026-12-12, "`dbCert` at stored index 0: the boot window's commit points", c8397ab880, a673a8a6f3)
**A commit point's image certificate** (I-B, I-L): `dbCertS`, or its image row replaced by the first start's boot
window (`bootWin`). Live only in the unborn store and the first start's payload; a born store's durable data carries
`dbCertS` (narrowed at the data handover at `Start`). -/
def dbCert (γ : SrvRaft) (r : Option Nat) (D : backend.Data) : IProp GF :=
  iprop((srvImageOn γ (metaIdx D) D ∨ ⌜bootWin D⌝) ∗
    (∃ m : Membership, confAt γ.cl (uint.nat (metaIdx D)) m ∗ confRowW γ.cl (metaIdx D) D m) ∗
    dsRt γ.cl r D)

theorem dbCertS_dbCert (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    dbCertS (GF := GF) γ r D ⊢ dbCert γ r D := by
  unfold dbCertS dbCert
  exact sep_mono or_intro_l .rfl

instance dbCertS_persistent (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    Persistent (dbCertS (GF := GF) γ r D) := by
  haveI : ∀ m, Persistent (confRowW (GF := GF) γ.cl (metaIdx D) D m) := fun m => by
    unfold confRowW; infer_instance
  unfold dbCertS; infer_instance

instance dbCert_persistent (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    Persistent (dbCert (GF := GF) γ r D) := by
  haveI : ∀ m, Persistent (confRowW (GF := GF) γ.cl (metaIdx D) D m) := fun m => by
    unfold confRowW; infer_instance
  unfold dbCert; infer_instance

/-- A certificate without provenance (a commit point's new data, `WDOk_payload`'s `r := none`) holds at any
provenance: the third arm of `dsRt` only adds. -/
theorem dsRt_none (cl : Cluster) (r : Option Nat) (D : backend.Data) :
    dsRt (GF := GF) cl none D ⊢ dsRt cl r D := by
  unfold dsRt
  refine or_mono .rfl (or_mono .rfl (pure_mono fun h => ?_))
  cases h

theorem dbCert_none (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    dbCert (GF := GF) γ none D ⊢ dbCert γ r D := by
  unfold dbCert
  exact sep_mono .rfl (sep_mono .rfl (dsRt_none γ.cl r D))

theorem dbCertS_none (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    dbCertS (GF := GF) γ none D ⊢ dbCertS γ r D := by
  unfold dbCertS
  exact sep_mono .rfl (sep_mono .rfl (dsRt_none γ.cl r D))

/-- **An image certificate's facts at any pinned KV names** (D1's `ρo` tie, ruled 2026-12-11): `srvImageOn`'s facts,
stated at its own `∃ γk`, hold at every `γk'` with the same pins (`kvPin`), e.g. the stopped incarnation's
`ρo.rd.kv`: the KV model reads only the pinned fields. -/
theorem srvImageOn_at (γ : SrvRaft) (γk' : KVNames) (hp : kvPin γ γk') (i : w64) (D : backend.Data) :
    srvImageOn (GF := GF) γ i D ⊢
      ∃ (A : List EntryModel) (u : Bool), srvRLogLb ⟨γ, [], W64 0⟩ A ∗
        ⌜uint.Z i = A.length ∧ imageRestAtOn γk' γ.boot i A A D ∧
          imageStOk (kvModel γk' A) (crevOf γk' A) ∧
          (claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim γk' A ∧ mvcc.svKeyOk D)⌝ ∗
        mvcc.api.mvccImage D (kvModel γk' A) (crevOf γk' A) u ∗
        (⌜i = W64 0⌝ ∨ srvCIPair γ.cl i (metaTermOf D)) := by
  unfold srvImageOn dbImageOn
  iintro ⟨⟨%γk, %hk, %A, %u, Hl, %hf, Hm⟩, Hp⟩
  have hk' : kvPin γ γk := hk
  obtain ⟨hi, hr, hs, hc⟩ := hf
  iexists A, u
  iframe Hl Hp
  rw [← kvPin_model hk' hp, ← kvPin_crev hk' hp]
  iframe Hm
  ipureintro
  refine ⟨by have : uint.Z (W64 0) = 0 := rfl; simp only at hi; omega, (kvPin_imageRestAtOn hk' hp _ _ _ _ _).1 (by simpa using hr), hs, ?_⟩
  rw [← kvPin_claim hk' hp]; simpa using hc

/-- (ledger 2026-12-12, 42423a0f48c; I-B, I-F) **A backend's image row with its boot-window guard `o`**: the network's
image certificate at the stored index, or, while `o` holds, a state of the first start's boot window; with the
membership and raft-term rows. `o` is `noRecord w` beside the WAL `w` at rest (`dbCertAt`) and the data's bit open
(`n < 3`, the stage counter's window: below `bootClosed`) in the born store. Monotone in `o` (`dbCertP_mono`). -/
def dbCertP (γ : SrvRaft) (o : Prop) (r : Option Nat) (D : backend.Data) : IProp GF :=
  iprop((srvImageOn γ (metaIdx D) D ∨ ⌜o ∧ bootWin D⌝) ∗
    (∃ m : Membership, confAt γ.cl (uint.nat (metaIdx D)) m ∗ confRowW γ.cl (metaIdx D) D m) ∗
    dsRt γ.cl r D)

instance dbCertP_persistent (γ : SrvRaft) (o : Prop) (r : Option Nat) (D : backend.Data) :
    Persistent (dbCertP (GF := GF) γ o r D) := by
  haveI : ∀ m, Persistent (confRowW (GF := GF) γ.cl (metaIdx D) D m) := fun m => by
    unfold confRowW; infer_instance
  unfold dbCertP; infer_instance

/-- The guard only weakens. -/
theorem dbCertP_mono (γ : SrvRaft) {o o' : Prop} (h : o → o') (r : Option Nat) (D : backend.Data) :
    dbCertP (GF := GF) γ o r D ⊢ dbCertP γ o' r D := by
  unfold dbCertP
  exact sep_mono (or_mono .rfl (pure_mono fun h' => ⟨h h'.1, h'.2⟩)) .rfl

/-- At a false guard, the strict certificate. -/
theorem dbCertP_false (γ : SrvRaft) {o : Prop} (ho : ¬ o) (r : Option Nat) (D : backend.Data) :
    dbCertP (GF := GF) γ o r D ⊣⊢ dbCertS γ r D := by
  unfold dbCertP dbCertS
  refine ⟨sep_mono (or_elim .rfl (pure_elim' fun h => absurd h.1 ho)) .rfl, sep_mono or_intro_l .rfl⟩

/-- At a true guard, the commit point's certificate. -/
theorem dbCertP_true (γ : SrvRaft) {o : Prop} (ho : o) (r : Option Nat) (D : backend.Data) :
    dbCertP (GF := GF) γ o r D ⊣⊢ dbCert γ r D := by
  unfold dbCertP dbCert
  refine ⟨sep_mono (or_mono .rfl (pure_mono fun h => h.2)) .rfl,
    sep_mono (or_mono .rfl (pure_mono fun h => ⟨ho, h⟩)) .rfl⟩

/-- (ledger 2026-12-12, a2f99606a30, 42423a0f48c) **The image row of a backend beside the WAL `w`** (I-B, I-F, I-S):
`dbCertP` at the guard `noRecord w`: the data is an image of what recovery from `w` rebuilds: the network's image
certificate at its stored index, or, while no `Save` of `w` wrote a record, a state of the first start's boot window
(recovery then discards it; every creator force-commits before `s.start`, `server.go:358-402`, `alarms.go:121`, whose
raft loop writes the first record, carrying `bootClosed`); with the membership and raft-term rows. `dbCert` and
`dbCertS` are its instances (`dbCertAt_noRecord`, `dbCertAt_saved`). -/
def dbCertAt (γ : SrvRaft) (w : Perennial.EtcdGrove.Robust.WalAbs) (r : Option Nat) (D : backend.Data) : IProp GF :=
  dbCertP γ (noRecord w) r D

instance dbCertAt_persistent (γ : SrvRaft) (w : Perennial.EtcdGrove.Robust.WalAbs) (r : Option Nat) (D : backend.Data) :
    Persistent (dbCertAt (GF := GF) γ w r D) := by
  unfold dbCertAt; infer_instance

/-- (ledger 2026-12-12, 42423a0f48c, as refined by the Data/K1 step 4 entries, fdcd861410f; I-B, I-F) **The data's
boot window is closed**: the persistent lower bound 3 of the data store's one-way stage counter `γb` (0: the boot rest
of a fresh start, where `removeBackendDurably` may run; 1: the backend opened at boot (`bootstrapBackend`), the window
still open and every commit pre-`Create`; 2: `Finalize` ran (`bootstrap.go:126`), the window still open; 3: closed at
the narrowing at `Start`; the born store keeps the authority). The WAL's certificate carries
`⌜¬ noRecord w⌝ → bootClosed γb` (its first record write takes it), so a WAL with a record implies the window closed. -/
def bootClosed (γb : GName) : IProp GF := monoNatLbOwn γb 3

instance bootClosed_persistent (γb : GName) : Persistent (bootClosed (GF := GF) γb) := by
  unfold bootClosed; infer_instance

instance bootClosed_timeless (γb : GName) : Timeless (bootClosed (GF := GF) γb) := by
  unfold bootClosed; infer_instance

/-- (Data/K1 step 4 entry; I-B, I-F) **The data store left its boot rest**: the stage counter `γb`'s lower bound 1
(the backend opened at boot, or a restart's store, allocated closed). No removal window is open past it: the born
store's rest arm holds `removeBackendDurably`'s window only at stage 0. -/
def bootOpened (γb : GName) : IProp GF := monoNatLbOwn γb 1

instance bootOpened_persistent (γb : GName) : Persistent (bootOpened (GF := GF) γb) := by
  unfold bootOpened; infer_instance

instance bootOpened_timeless (γb : GName) : Timeless (bootOpened (GF := GF) γb) := by
  unfold bootOpened; infer_instance

/-- A closed window is past the boot rest. -/
theorem bootOpened_of_closed (γb : GName) : bootClosed (GF := GF) γb ⊢ bootOpened γb := by
  unfold bootClosed bootOpened
  iintro H
  iapply monoNatLbOwn_le 1 (by omega) $$ H

/-- The stage counter's authority at `n` beside `bootOpened`: `n` is past the boot rest. -/
theorem bootOpened_pos (γb : GName) (q : Qp) (n : Nat) :
    monoNatAuthOwn (GF := GF) γb q n ∗ bootOpened γb ⊢ monoNatAuthOwn γb q n ∗ ⌜0 < n⌝ := by
  iintro ⟨Ha, #Hc⟩
  iunfold bootOpened at Hc
  icases monoNatLbOwn_valid γb q n 1 $$ [Ha] Hc with %h
  · iexact Ha
  iframe Ha
  ipureintro; have := h.2; omega

/-- (42423a0f48c) **The joint crash outcome**: the data's stage at `n` and the WAL's half at `w` give `n < 3 → noRecord w`
(the window open means the WAL has no record). -/
theorem bootBit_noRecord (γb : GName) (q : Qp) (n : Nat) (w : Perennial.EtcdGrove.Robust.WalAbs) :
    monoNatAuthOwn (GF := GF) γb q n ∗ □ (⌜¬ noRecord w⌝ → bootClosed γb) ⊢ ⌜n < 3 → noRecord w⌝ := by
  iintro ⟨Ha, #Hw⟩
  by_cases hw : noRecord w
  · ipureintro; exact fun _ => hw
  · ihave #Hc := Hw $$ %hw
    iunfold bootClosed at Hc
    icases monoNatLbOwn_valid γb q n 3 $$ Ha Hc with %h
    ipureintro; intro h0; have := h.2; omega

/-- (42423a0f48c) **The born store's row becomes the at-rest row at a crash**: the data's bit at `n`, its row at the
guard `n < 3`, and the WAL's half at the crashed `w'` give the row beside `w'`. -/
theorem dbCertP_bit_crash (γ : SrvRaft) (γb : GName) (q : Qp) (n : Nat) (w' : Perennial.EtcdGrove.Robust.WalAbs)
    (r : Option Nat) (D : backend.Data) :
    monoNatAuthOwn (GF := GF) γb q n -∗ □ (⌜¬ noRecord w'⌝ → bootClosed γb) -∗ dbCertP γ (n < 3) r D -∗
      monoNatAuthOwn γb q n ∗ dbCertAt γ w' r D := by
  iintro Ha #Hw Hc
  ihave %h := bootBit_noRecord γb q n w' $$ [Ha]
  · isplitl [Ha]
    · iexact Ha
    · iexact Hw
  iframe Ha
  iunfold dbCertAt
  iapply dbCertP_mono γ h r D $$ Hc

/-- Beside a WAL with a record, the image row is the strict certificate. -/
theorem dbCertAt_saved (γ : SrvRaft) {w : Perennial.EtcdGrove.Robust.WalAbs} (hw : ¬ noRecord w) (r : Option Nat)
    (D : backend.Data) : dbCertAt (GF := GF) γ w r D ⊣⊢ dbCertS γ r D :=
  dbCertP_false γ hw r D

/-- Beside a WAL without a record, the image row is the commit point's certificate. -/
theorem dbCertAt_noRecord (γ : SrvRaft) {w : Perennial.EtcdGrove.Robust.WalAbs} (hw : noRecord w) (r : Option Nat)
    (D : backend.Data) : dbCertAt (GF := GF) γ w r D ⊣⊢ dbCert γ r D :=
  dbCertP_true γ hw r D

/-- The image row crosses the WAL's crash. -/
theorem dbCertAt_crash (γ : SrvRaft) {w w' : Perennial.EtcdGrove.Robust.WalAbs}
    (hc : Perennial.EtcdGrove.Robust.walAbsCrash w w') (r : Option Nat) (D : backend.Data) :
    dbCertAt (GF := GF) γ w r D ⊢ dbCertAt γ w' r D :=
  dbCertP_mono γ (noRecord_crash hc) r D

end defs

section gen
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors}
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The image certificate is the same at every generation** (D10: the durable backend crosses the crash with it):
`srvImageOn` by `srvImageM_gen` (mvcc's `mvccImage_gen`); the membership and raft-term rows are global ghost state
(raft's committed log, `confAt`) and pure facts. Both generations at the Go context `lctx`. -/
theorem dbCert_gen (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF)
    (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    dbCert (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) γ r D ⊢
      dbCert (hG := ⟨G, { L' with goose_go_local_context := lctx }⟩) γ r D := by
  unfold dbCert
  exact sep_mono (or_mono (srvImageM_gen G L L' γ (metaIdx D) D) .rfl) .rfl

/-- `dbCertS` likewise. -/
theorem dbCertS_gen (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF)
    (γ : SrvRaft) (r : Option Nat) (D : backend.Data) :
    dbCertS (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) γ r D ⊢
      dbCertS (hG := ⟨G, { L' with goose_go_local_context := lctx }⟩) γ r D := by
  unfold dbCertS
  exact sep_mono (srvImageM_gen G L L' γ (metaIdx D) D) .rfl

/-- `dbCertP` likewise. -/
theorem dbCertP_gen (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF)
    (γ : SrvRaft) (o : Prop) (r : Option Nat) (D : backend.Data) :
    dbCertP (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) γ o r D ⊢
      dbCertP (hG := ⟨G, { L' with goose_go_local_context := lctx }⟩) γ o r D := by
  unfold dbCertP
  exact sep_mono (or_mono (srvImageM_gen G L L' γ (metaIdx D) D) .rfl) .rfl

/-- `dbCertAt` likewise. -/
theorem dbCertAt_gen (G : GooseGlobalGS HasLC.hasLC GF) (L L' : GooseLocalGS GF)
    (γ : SrvRaft) (w : Perennial.EtcdGrove.Robust.WalAbs) (r : Option Nat) (D : backend.Data) :
    dbCertAt (hG := ⟨G, { L with goose_go_local_context := lctx }⟩) γ w r D ⊢
      dbCertAt (hG := ⟨G, { L' with goose_go_local_context := lctx }⟩) γ w r D :=
  dbCertP_gen G L L' γ (noRecord w) r D

end gen

end Skel
end etcd_dist
end EtcdGrove
end Perennial
