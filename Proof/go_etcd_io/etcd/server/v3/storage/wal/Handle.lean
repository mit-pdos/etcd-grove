/- Lean-first (no Rocq counterpart).

# The open WAL's handle over `fsExt` (W6 of `notes/wal-fsext-plan.md`; "W6 implementation log")

What a `*wal.WAL` in append mode owns, and the vocabulary of `Save`, `SaveSnapshot`, `Sync` and
their helpers (`saveEntry`, `saveState`, `saveCrc`, `sync`, `cut`).

* **The tail's stream** (`tailStream Mr H md cuts`): the intended bytes of the last segment, the
  frames of its records (`Abs.lean`'s `segStream` at the last segment, over the concrete codec
  `walCodec`); `tailCrc`: the encoder's CRC after every record of the WAL (the chain's end).
* **The tail's writer** (plan W6 log, "the crash-aware tail write"): the tail is crash-tracked (half
  of its `OsMeta` and bytes in `walInv`), so it is written as a *guarded* stream
  (`io.writerStreamP`, `Proof/io/WriterStream.lean`) accepting only the bytes it is meant to hold:
  `tailOk Mr H md cuts o0 sz ys` (`ys` a prefix of the intended stream past `o0`, inside the
  preallocated size `sz`). Its state `walTailW` (the file, its offset `o0 + |out|`, the program's
  halves of the tail's `OsMeta` and bytes, the handle's key to the invariant's tail record
  `walTailKey dir γ` and its half of the tail record `(H, md, cuts, o0 + |out|, ino, none)`,
  `walTailsRes`, `Inv.lean`): the record ties the program's `H` to the invariant's, so that a
  write step, opening `walInv`, knows the bytes are the stream's. `wal.tailWriter` is the
  contract (each `pwrite` step opens `walInv` with `notCrashed`, `wp_atomic_nc`); the encoder's
  and page writer's specs over it are `encoder.encode.specP` (`encoder__encodeG.lean`).
* **The handle** (`walHandleIn Mr w dir h`, `h : WalHS`): the struct's fields, the encoder over
  the tail with its CRC at `tailCrc` and its pending bytes, the stream split
  `take o0 ++ out ++ pend = tailStream`, the tail's lock and file, the last hard state at
  `w.state`, the indices `enti`/`snapi`, the pipeline (`walPipeH`, `Pipe.lean`), and the ghost handle
  (`walOpenW`). `walOpenWF Mr w dir` seals it: the client-facing handle of the specs.
* **The raft messages** `Save` reads (`WalPbIn`): the part cannot import the main tree's `hsRO`/
  `entRoC` (the raft-root clash, plan §10), so the specs are over predicates a client
  instantiates, with the laws (`MustMarshalMessage`, `GetIndex`, `IsEmptyHardState`, `MustSync`)
  taken as hypotheses by the proofs.
* **The invariant's tail conjunct** (`walTailsRes`, `Inv.lean`): per WAL with an open handle, the
  other half of the tail record, the layout's (`tailG`), and F-Z.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateDefs
public import Proof.os.TcKnows
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Pipe
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.EncDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Codec
public import Proof.os.Off
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.newFileEncoder
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage.wal
public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.LockLemmas
public import Perennial.Ghost.GhostVar
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Fs WalEnc

/-! ## The tail's stream (pure) -/

section pure
variable [GooseExts]

/-- **The intended bytes of the last segment** of the history `H` (metadata `md`, cut positions
`cuts`): `segStream walCodec Mr d cuts cuts.length` of a WAL with that history. -/
def tailStream (Mr : WalMarshal) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) :
    List w8 :=
  recFrames walCodec ((chainSegs walCodec 0#32
    (segsDs Mr md true [] (segsOf (histN H) cuts))).getD cuts.length [])

/-- The records of the last segment (CRCs chained). -/
def tailRecs (Mr : WalMarshal) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) :
    List WalRec :=
  (chainSegs walCodec 0#32 (segsDs Mr md true [] (segsOf (histN H) cuts))).getD cuts.length []

/-- Every record of the WAL (CRCs chained). -/
def allRecs (Mr : WalMarshal) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) :
    List WalRec :=
  recsOfSegs walCodec Mr md (segsOf (histN H) cuts)

/-- **The encoder's CRC after every record of the WAL.** -/
def tailCrc (Mr : WalMarshal) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) : w32 :=
  chainEnd walCodec 0#32 (recsOfSegs walCodec Mr md (segsOf (histN H) cuts))

theorem tailStream_recs (Mr : WalMarshal) (H : List (WalOpG WalEnt)) (md : List w8)
    (cuts : List Nat) : tailStream Mr H md cuts = recFrames walCodec (tailRecs Mr H md cuts) := rfl

theorem tailStream_eq (Mr : WalMarshal) (d : WalDur) (cuts : List Nat) :
    tailStream Mr d.H d.metadata cuts = segStream walCodec Mr d cuts cuts.length := rfl

/-- **The program's knowledge of its open WAL** (`walHandleIn`): the history (the last operation's
last `rest` records not yet encoded: `Save` commits its operation before encoding it), the
metadata, the cuts, the tail's inode, the encoder's start offset `o0` in the tail, the bytes its
writer has accepted (`out`) and its page writer's pending bytes (`pend`), the hard state at
`w.state` (`st`), the ghost name of the tail's record (`γ`, `walTailsRes`), the tail's size `sz`
(preallocated), the indices `enti`/`snapi`, and the files the handle's pipeline has handed over
(`pc`: its `count`, which restarts at 0 with each `Open`/`Create`, unlike `cuts`, which counts the
cuts of the WAL read back too; `cut` names its file `count % 2`, a signed remainder, so needs
`pc + 2 < 2^63`). -/
structure WalHS where
  H : List (WalOpG WalEnt)
  md : List w8
  cuts : List Nat
  ino : Ino
  o0 : Nat
  out : List w8
  pend : List w8
  rest : Nat
  st : HardStateM
  γ : GName
  sz : Nat
  enti : w64
  snapi : w64
  pc : Nat
  /-- `w.state` may be nil (only after `Create`, until `Save`'s nil check; P6). -/
  stNil : Bool := false
  /-- The WAL's incarnation (P6b, `notes/wal-p6b-design.md`): the handle's ghost record's, current while
  the handle holds the lock (`walOpenWI`). -/
  inc : Nat := 0
  /-- The pipeline's fraction of the path to the directory (P6b fix A, loans): the fraction of the WAL's
  name the handle's record lends it (`walHLoans`), which `Close` returns. -/
  qp : Qp := 1

/-- The tail's records encoded so far (all but the last `rest`). -/
def WalHS.encRecs (Mr : WalMarshal) (h : WalHS) : List WalRec :=
  (tailRecs Mr h.H h.md h.cuts).take ((tailRecs Mr h.H h.md h.cuts).length - h.rest)

/-- The encoder's CRC: the chain's after every record encoded so far. -/
def WalHS.crc (Mr : WalMarshal) (h : WalHS) : w32 :=
  chainEnd walCodec 0#32 ((allRecs Mr h.H h.md h.cuts).take ((allRecs Mr h.H h.md h.cuts).length - h.rest))

/-- The bytes of the tail the encoder has accepted: the frames of the records encoded so far,
split (`take o0 ++ out ++ pend`), the first `o0` the file's before the encoder was made. -/
def WalHS.Split (Mr : WalMarshal) (h : WalHS) : Prop :=
  (recFrames walCodec (h.encRecs Mr)).take h.o0 ++ h.out ++ h.pend = recFrames walCodec (h.encRecs Mr) ∧
    h.o0 ≤ (recFrames walCodec (h.encRecs Mr)).length ∧
    h.rest ≤ (tailRecs Mr h.H h.md h.cuts).length

/-- **A quiescent handle**: every record encoded, `w.state` the last saved hard state. -/
def WalHS.Done (h : WalHS) : Prop := h.rest = 0 ∧ h.st = walLastHS (h.H.map WalOpG.toM)

/-- **The highest snapshot record's index of `P`** (0 if none): `walLastIdx`'s second fold
(`walLastIdx_snap`). `w.snapi` bounds it in every state of the handle (`SaveSnapshot` raises
`w.snapi` to the maximum, S/wal.go:1161; `ReadAll` to every snapshot record it reads, :576, which
are all those above the first segment it reads, the names being increasing). -/
def walMaxSnapIdx (P : WalHist) : Nat :=
  P.foldl (fun x o => match o with
    | .save _ _ => x
    | .snap m _ => max x (uint.nat m.Index')
    | .drop _ => x) 0

theorem walLastIdx_snap (P : WalHist) :
    walLastIdx P = max (P.foldl (fun x o => match o with
      | .save _ es => (es.getLast?.map (fun e => uint.nat e.Index')).getD x
      | .snap _ _ => x
      | .drop _ => x) 0) (walMaxSnapIdx P) := rfl

/-- **The bytes a batch of entries takes in the WAL**, over-approximated: each entry's encoding plus 64
bytes (its record's type, CRC and length fields, the frame's length word and padding; `frame_walRecEnc_tight`,
`StreamBound.lean`), summed (`Save`'s premise; ledger 2026-11-14, "the batch's size"). -/
def walBatchBytes (Mr : WalMarshal) (es : List EntryM) : Nat :=
  (es.map (fun e => (Mr.encEntry e).length + 64)).sum

end pure

/-! ## The raft messages `Save` reads -/

section pb
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- See the file header. `hsIn p hs`: the `*raftpb.HardState` `p` (`nil` read as the zero state)
holds `hs`, frozen; `entIn l e`: the `*raftpb.Entry` `l` holds `e`, frozen; `snapIn sp md`: the
`*walpb.Snapshot` `sp` of metadata `md`, frozen (`walSnapAt`'s object). Persistent. -/
structure WalPbIn (GF : BundledGFunctors) where
  hsIn : Loc → HardStateM → IProp GF
  entIn : Loc → EntryM → IProp GF
  hsIn_persistent : ∀ p hs, Persistent (hsIn p hs)
  entIn_persistent : ∀ l e, Persistent (entIn l e)

attribute [instance] WalPbIn.hsIn_persistent WalPbIn.entIn_persistent

/-- The entries `esL` hold `es`. -/
def walEntsIn (P : WalPbIn GF) (esL : List Loc) (es : List EntryM) : IProp GF :=
  iprop([∗list] l; e ∈ esL; es, P.entIn l e)

end pb

/-! ## The tail's guard -/

/-- **What the tail's writer accepts** (`io.writerStreamP`'s guard): the bytes after the encoder's
start `o0` are a prefix of the tail's intended stream past `o0`, inside the preallocated size `sz`. -/
def tailOk [GooseExts] (Mr : WalMarshal) (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat)
    (o0 sz : Nat) (ys : List w8) : Prop :=
  ys <+: (tailStream Mr H md cuts).drop o0 ∧ o0 + ys.length ≤ sz

/-- **The candidates of every byte past the tail's size known, across a sync** (W6 log, sixteenth
session, finding 1): zeros known from `z` on (at least the size, `MetaOk.zf`), the candidates of the
bytes between the size and `z` known (`tc`: a truncate's cut-off bytes, a write's announced bytes past
the size, `pwPostK true`), and the page cache known zero to the end of the page holding `z` (or `z`
page-aligned at the size), so that a sync (`OsMeta.synced`: `tc` forgotten, zeros from `syncZ` on)
leaves the zeros known from the size on (`OsMeta.synced_zf_size`). A write past the size reads these
candidates (`wp_osPWriteFinishK`'s `zs`); a write landing up to `z` raises `cz` to its end's page
(`Fs.pwCz`). -/
def TailZ (m : Fs.OsMeta) : Prop :=
  ∃ z, m.zf = some z ∧ m.size ≤ z ∧ Fs.pageEnd z ≤ max m.size m.cz ∧
    ∀ b, m.size ≤ b → b < z → ∃ c, m.tc !! b = some c

theorem TailZ.ge {m : Fs.OsMeta} (h : TailZ m) : ∀ z, m.zf = some z → m.size ≤ z := by
  obtain ⟨z0, h0, h1, -⟩ := h
  intro z hz; rw [h0, Option.some.injEq] at hz; subst hz; exact h1

/-- What a sync needs of `TailZ` (`OsMeta.syncZ` is the size). -/
theorem TailZ.pageEnd_size {m : Fs.OsMeta} (h : TailZ m) : Fs.pageEnd m.size ≤ max m.size m.cz := by
  obtain ⟨z, -, h1, h2, -⟩ := h
  exact Nat.le_trans (Fs.pageEnd_mono h1) h2

/-- **A sync keeps `TailZ`**, given the page cache known zero to the end of the size's page. -/
theorem TailZ.synced_of {m : Fs.OsMeta} (hB : Fs.pageEnd m.size ≤ max m.size m.cz) :
    TailZ m.synced := by
  have hz : m.syncZ = m.size := by
    unfold Fs.OsMeta.syncZ; have := Fs.le_pageEnd m.size; split <;> omega
  refine ⟨m.size, by simp [Fs.OsMeta.synced, hz], by simp [Fs.OsMeta.synced], ?_, ?_⟩
  · simp only [Fs.OsMeta.synced]; exact hB
  · intro b h1 h2; simp only [Fs.OsMeta.synced] at h1; omega

theorem TailZ.synced {m : Fs.OsMeta} (h : TailZ m) : TailZ m.synced := TailZ.synced_of h.pageEnd_size

/-- **A write inside the size keeps `TailZ`** (the zeros known and the candidates past the size
untouched, `cz` raised at most). -/
theorem TailZ.pwPost_in {m : Fs.OsMeta} {off n k : Nat} (h : TailZ m) (hin : off + n ≤ m.size)
    (hk : k ≤ n) : TailZ (Fs.pwPost m off n k) := by
  obtain ⟨z, hz, h1, h2, h3⟩ := h
  have hmin : min off m.size = off := by omega
  have hsz : (Fs.pwPost m off n k).size = m.size := by
    simp only [Fs.pwPost, Fs.pwSize]; split <;> omega
  have hzf : (Fs.pwPost m off n k).zf = some z := by
    simp only [Fs.pwPost, Fs.announce_zf, hz, hmin, Option.map_some, Option.some.injEq]
    split <;> omega
  refine ⟨z, hzf, by rw [hsz]; exact h1, ?_, ?_⟩
  · rw [hsz]; have := Fs.le_pwCz m off n k; show Fs.pageEnd z ≤ max m.size (Fs.pwCz m off n k); omega
  · intro b hb1 hb2
    rw [hsz] at hb1
    obtain ⟨c, hc⟩ := h3 b hb1 hb2
    refine ⟨c, ?_⟩
    show (m.announce (min off m.size) (off + n) (max m.size (off + n))).tc !! b = some c
    rw [Fs.announce_tc, if_neg (by simp [Fs.inRange]; omega)]; exact hc

/-- **Nothing but zeros known past `hi`** (I3b; W6 log, twenty-first session, finding C, amended in the
twenty-second): each candidate `m` knows of a byte at or past the largest size a crash may leave is a zero,
stamped 0 or by a known resize (a truncate announces its zeros up to the end of the page past the old size,
which may pass `hi`). True of a handle's tail (`OsMeta.synced`: nothing known but the zeros past `zf`; a
write or a truncate raises `hi` past every candidate it adds but the truncate's zeros), not of a crash's
tail (`ZeroToEnd`'s window: the disk's bytes past its size). With `|old| ≤ hi`, a zero stamped 0 past `hi`
is `old`'s byte (`WinShape`): what the writer past the size needs of the bytes it grows over. -/
def PastZ (m : Fs.OsMeta) : Prop :=
  ∀ b c, m.hi ≤ b → m.pc b = some c → ∀ q ∈ c, q.1 = 0 ∧ (q.2 = 0 ∨ q.2 ∈ m.rz)

/-- `PastZ` of `M` from `m`'s: `M`'s candidates past its `hi` are `m`'s or the zero. -/
theorem PastZ.of_pc {m M : Fs.OsMeta} (h : PastZ m) (hhi : m.hi ≤ M.hi) (hrz : ∀ x ∈ m.rz, x ∈ M.rz)
    (hpc : ∀ b c, M.hi ≤ b → M.pc b = some c → m.pc b = some c ∨ c = [(0, 0)]) : PastZ M := by
  intro b c hb hc q hq
  rcases hpc b c hb hc with h1 | rfl
  · obtain ⟨h1, h2⟩ := h b c (by omega) h1 q hq
    exact ⟨h1, h2.imp_right (hrz _)⟩
  · simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inl rfl⟩

/-- The candidate list of the zeros known past `zf`. -/
theorem pc_zf_cases {M : Fs.OsMeta} {b : Nat} {c : Fs.Cands} (ht : M.tc !! b = none)
    (hc : M.pc b = some c) : c = [(0, 0)] := by
  unfold Fs.OsMeta.pc at hc
  rw [ht] at hc
  cases hz : M.zf with
  | none => rw [hz] at hc; cases hc
  | some z =>
    rw [hz] at hc
    dsimp only at hc
    split at hc
    · exact (Option.some.inj hc).symm
    · cases hc

/-- **A change's first step keeps `PastZ`** (it forgets candidates and raises `hi`). -/
theorem PastZ.announce {m : Fs.OsMeta} (h : PastZ m) (lo hi tg : Nat) : PastZ (m.announce lo hi tg) := by
  refine h.of_pc (by simp only [Fs.announce_hi]; omega) (by simp) fun b c _ hc => ?_
  cases ht : (m.announce lo hi tg).tc !! b with
  | none => exact .inr (pc_zf_cases ht hc)
  | some c1 =>
    have ht' := ht
    rw [Fs.announce_tc] at ht'
    split at ht'
    · cases ht'
    · left
      unfold Fs.OsMeta.pc at hc ⊢
      rw [ht] at hc; rw [ht']; exact hc

/-- **A write keeps `PastZ`** (`pwPost`: the announcement, its size and `cz`). -/
theorem PastZ.pwPost {m : Fs.OsMeta} (h : PastZ m) (off n k : Nat) : PastZ (Fs.pwPost m off n k) :=
  h.announce (min off m.size) (off + n) (max m.size (off + n))

/-- **A sync gives `PastZ`** (nothing known but the zeros past `zf`). -/
theorem PastZ.synced (m : Fs.OsMeta) : PastZ m.synced := by
  intro b c _ hc q hq
  rw [pc_zf_cases (M := m.synced) (GMap.lookup_empty b) hc] at hq
  simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inl rfl⟩

/-- **A resize's outcome keeps `PastZ`**, its candidates past the old size from `m`'s or zeros of a
known stamp (`TcFrom`, `os.ftDoneH`'s), from at most its `hi` on. -/
theorem PastZ.of_tcFrom {m M : Fs.OsMeta} {s : Nat} (h : PastZ m) (hf : Fs.TcFrom m s M.tc M.rz)
    (hs : s ≤ M.hi) (hhi : m.hi ≤ M.hi) : PastZ M := by
  intro b c hb hc q hq
  cases ht : M.tc !! b with
  | none =>
    rw [pc_zf_cases ht hc] at hq
    simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inl rfl⟩
  | some c1 =>
    have e : c = c1 := by
      unfold Fs.OsMeta.pc at hc; rw [ht] at hc; exact (Option.some.inj hc).symm
    subst e
    rcases hf.2 b c (by omega) ht q hq with ⟨c0, h0, hq0⟩ | hz
    · obtain ⟨h1, h2⟩ := h b c0 (by omega) h0 q hq0
      exact ⟨h1, h2.imp_right (hf.1 _)⟩
    · exact hz

/-- **A candidate known at or past `hi` has the window's shape** (W6 log, twenty-third session, task 1):
with `PastZ` and `old` no longer than `hi` (`WalAbsD.oldHi_any`), a zero stamped 0 there is `old`'s byte
(zero past `old`); with no resize known (`m.rz = []`, the handle's `NoRzW`) nothing else. What the writer past the size needs of the
bytes it grows over (`pwTail`'s `m.pc b`). -/
theorem PastZ.winShape {m : Fs.OsMeta} (h : PastZ m) (hrz : m.rz = []) {S old : List w8}
    (hold : old.length ≤ m.hi) {b : Nat} {c : Fs.Cands} (hb : m.hi ≤ b) (hc : m.pc b = some c) :
    ∀ q ∈ c, WinShape S old m.rz b q := by
  intro q hq
  obtain ⟨h1, h2⟩ := h b c hb hc q hq
  rcases h2 with h2 | h2
  · left
    have e : old.getD b 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [e, ← h1, ← h2]
  · rw [hrz] at h2; cases h2

/-- **No resize since the last sync** (W1-H, mechanism A of `notes/axiom-review/w1-restate.md` §8): the
client knows of no resize's zeros on the tail. True of a handle's tail but between `cut`'s truncate and its
fdatasync (`TailMetaT`): a sync forgets the resize stamps (`OsMeta.synced`), a write keeps them
(`announce_rz`), and only a resize that lands with its cut-off candidates known adds one. So no candidate
of the tail is a resize's zero (`WinShape`'s resize case is void for it): what the commit
(`walTail_append`) needs to grow the stream over the tail's bytes. Stated with `rz` (the stamp-agnostic
form needs the write position, which `walTailW`'s meta predicate does not see: §9); restated when `rz` goes. -/
def NoRzW (m : Fs.OsMeta) : Prop := m.rz = []

theorem NoRzW.synced (m : Fs.OsMeta) : NoRzW m.synced := rfl

/-- **A write keeps `NoRzW`** (`announce_rz`). -/
theorem NoRzW.pwPost {m : Fs.OsMeta} (h : NoRzW m) (off n k : Nat) : NoRzW (Fs.pwPost m off n k) := by
  unfold NoRzW at *; simpa [Fs.pwPost] using h

/-- **The strict `PastZ`** (W1-J; `notes/axiom-review/w1-restate.md` §8 step (2)): with no resize since
the last sync (`NoRzW`), the candidates past `hi` are only the zero stamped 0. What the written tail
(`TailMeta`/`TailMetaW`) knows past its `hi`; `TailMetaT` (`cut`'s truncate window) has only `PastZ`. -/
theorem PastZ.strict {m : Fs.OsMeta} (h : PastZ m) (hr : NoRzW m) :
    ∀ b c, m.hi ≤ b → m.pc b = some c → ∀ q ∈ c, q = (0, 0) := by
  intro b c hb hc q hq
  obtain ⟨h1, h2⟩ := h b c hb hc q hq
  unfold NoRzW at hr
  rw [hr] at h2
  rcases h2 with h2 | h2
  · exact Prod.ext h1 h2
  · simp at h2

/-- **What the program knows of the tail's `OsMeta` `m` and bytes `bs`** (`walTailW`): all its bytes,
no mappings, the candidates past its size (`TailZ`: zeros known past it, `MetaOk.zf`, a fact of the
state, which the WAL invariant does not keep and a step's crash condition needs, `crashOkA_tail`'s
`hzf`), no resize window open on it (`SegExact`: a crash leaves it with its size; the invariant's
static relation does not say so of the last segment, I3b), and nothing but zeros known past it (`PastZ`;
W6 log, twenty-second session), and no resize since the last sync (`NoRzW`, W1-I). -/
def TailMeta (m : Fs.OsMeta) (bs : List Fs.ByteG) : Prop :=
  bs.length = m.size ∧ m.maps = ∅ ∧ TailZ m ∧ m.lo = m.size ∧ m.hi = m.size ∧ PastZ m ∧ NoRzW m

/-- **`TailMeta` with a resize window open** (I3b, `wal-tc3`): a write past the preallocated size (`Save`
writes past it, then cuts); its size lands at the write's end, a crash may leave any size in
`[lo, hi]` (`SegExact` fails). Otherwise as `TailMeta`, with no resize since the last sync (`NoRzW`):
the window of `cut`'s truncate is `TailMetaT`'s. -/
def TailMetaW (m : Fs.OsMeta) (bs : List Fs.ByteG) : Prop :=
  bs.length = m.size ∧ m.maps = ∅ ∧ TailZ m ∧ m.lo ≤ m.size ∧ m.size ≤ m.hi ∧ PastZ m ∧ NoRzW m

/-- **The tail in `cut`'s truncate window** (I3b, `wal-tc3`; W1-H): from `cut`'s truncate of the tail at
its write position until `cut`'s fdatasync (`os.File.Truncate.specWalTail`'s post, `WAL.sync.specCut`'s
pre). The truncate lands its size (`rsPost true m tg tg`: `lo = size = tg`, `hi` the old size) and
announces its zeros, a known resize's (`OsMeta.rz`); a crash may leave any size in `[lo, hi]`. As
`TailMetaW` without `NoRzW`. -/
def TailMetaT (m : Fs.OsMeta) (bs : List Fs.ByteG) : Prop :=
  bs.length = m.size ∧ m.maps = ∅ ∧ TailZ m ∧ m.lo ≤ m.size ∧ m.size ≤ m.hi ∧ PastZ m

theorem TailMeta.win {m : Fs.OsMeta} {bs : List Fs.ByteG} (h : TailMeta m bs) : TailMetaW m bs :=
  ⟨h.1, h.2.1, h.2.2.1, Nat.le_of_eq h.2.2.2.1, Nat.le_of_eq h.2.2.2.2.1.symm, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2⟩

theorem TailMeta.noRz {m : Fs.OsMeta} {bs : List Fs.ByteG} (h : TailMeta m bs) : NoRzW m :=
  h.2.2.2.2.2.2

theorem TailMetaW.winT {m : Fs.OsMeta} {bs : List Fs.ByteG} (h : TailMetaW m bs) : TailMetaT m bs :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem TailMetaW.noRz {m : Fs.OsMeta} {bs : List Fs.ByteG} (h : TailMetaW m bs) : NoRzW m :=
  h.2.2.2.2.2.2

/-- The written tail's strict `PastZ` (`PastZ.strict`). -/
theorem TailMetaW.pastZ0 {m : Fs.OsMeta} {bs : List Fs.ByteG} (h : TailMetaW m bs) :
    ∀ b c, m.hi ≤ b → m.pc b = some c → ∀ q ∈ c, q = (0, 0) :=
  h.2.2.2.2.2.1.strict h.2.2.2.2.2.2

theorem TailMeta.pastZ {m : Fs.OsMeta} {bs : List Fs.ByteG} (h : TailMeta m bs) : PastZ m :=
  h.2.2.2.2.2.1

theorem TailMetaW.pastZ {m : Fs.OsMeta} {bs : List Fs.ByteG} (h : TailMetaW m bs) : PastZ m :=
  h.2.2.2.2.2.1

theorem TailMetaT.pastZ {m : Fs.OsMeta} {bs : List Fs.ByteG} (h : TailMetaT m bs) : PastZ m :=
  h.2.2.2.2.2

/-- **No resize window open on the tail, or its least crash size at most the write position `wr`**
(`walTailW`'s; I3b, W6 log, twenty-second session, option (A) of the twenty-first): true of a handle at
rest (a window is opened by a truncate to `wr`, which sets `lo = wr`, or by a write past the size, whose
completion ends at `wr ≥ lo`; a failed one loses the handle), not of the invariant (a write past the
size from an exact tail keeps `lo` at the size until it completes). The truncate at `wr` needs it of a
window (`os.truncSup`'s `P`, `walTail_truncSup`). -/
def LoWr (m : Fs.OsMeta) (wr : Nat) : Prop := (m.lo = m.size ∧ m.hi = m.size) ∨ m.lo ≤ wr

theorem LoWr.of_exact {m : Fs.OsMeta} {wr : Nat} (h1 : m.lo = m.size) (h2 : m.hi = m.size) :
    LoWr m wr := .inl ⟨h1, h2⟩

theorem TailMeta.loWr {m : Fs.OsMeta} {bs : List Fs.ByteG} (h : TailMeta m bs) (wr : Nat) : LoWr m wr :=
  .inl ⟨h.2.2.2.1, h.2.2.2.2.1⟩

theorem LoWr.mono {m : Fs.OsMeta} {wr wr' : Nat} (h : LoWr m wr) (hw : wr ≤ wr') : LoWr m wr' := by
  rcases h with h | h
  · exact .inl h
  · exact .inr (Nat.le_trans h hw)

theorem tailOk_prefix [GooseExts] {Mr : WalMarshal} {H : List (WalOpG WalEnt)} {md : List w8}
    {cuts : List Nat} {o0 sz : Nat} {xs ys : List w8} (h : xs <+: ys)
    (hy : tailOk Mr H md cuts o0 sz ys) : tailOk Mr H md cuts o0 sz xs :=
  ⟨h.trans hy.1, Nat.le_trans (Nat.add_le_add_left h.length_le _) hy.2⟩

/-! ## The tail and the handle -/

/-! ## `w.state`: canonical (P6, the torn-`Save` fix)

`Save` with entries and an empty `st` writes `w.state`'s state record (`encodeState(w.state)`), so the
bytes it marshals to must be the state's encoding `Mr.encState`, also when it is empty: `w.state` is
only ever `&raftpb.HardState{}`, a state decoded from a record or a non-empty `st`, whose content is
canonical (a raft `Ready`'s empty hard state, with explicit zero fields, never reaches it).
`notes/wal-p6-handoff.md`, "Coordinator's answer". -/

section st
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`pbutil.MustMarshalMessage(sp)` marshals `sp` to `Mr.encState hs`**, a non-nil slice. -/
def walStMarsh (Mr : WalMarshal) (sp : Loc) (hs : HardStateM) : IProp GF :=
  iprop(□ ∀ Φ, isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.pbutil -∗
    (∀ d : GoSlice, d ↦* Mr.encState hs -∗ ⌜d ≠ slice.nil⌝ -∗ Φ #d) -∗
    WP (App (Val (@! go_etcd_io.etcd.pkg.v3.pbutil.MustMarshalMessage))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.raft.v3.raftpb.HardState.ty) #sp))) {{ Φ }})

instance walStMarsh_persistent (Mr : WalMarshal) (sp : Loc) (hs : HardStateM) :
    Persistent (walStMarsh (GF := GF) Mr sp hs) := by
  unfold walStMarsh; infer_instance

/-- **`w.state`'s pointer**: it holds `hs` (`P.hsIn`), when not nil marshals to its encoding, and is
not nil unless `nil` (the handle's `stNil`). -/
def walStIn (P : WalPbIn GF) (Mr : WalMarshal) (sp : Loc) (hs : HardStateM) (nil : Bool := false) :
    IProp GF :=
  iprop(P.hsIn sp hs ∗ (⌜sp ≠ null⌝ -∗ walStMarsh Mr sp hs) ∗ ⌜nil = false → sp ≠ null⌝)

instance walStIn_persistent (P : WalPbIn GF) (Mr : WalMarshal) (sp : Loc) (hs : HardStateM) (nil : Bool) :
    Persistent (walStIn (GF := GF) P Mr sp hs nil) := by
  unfold walStIn; infer_instance

theorem walStIn_null (P : WalPbIn GF) (Mr : WalMarshal) (hs : HardStateM) :
    P.hsIn null hs ⊢ walStIn P Mr null hs true := by
  iintro #H
  unfold walStIn
  isplitr
  · iexact H
  isplitr
  · iintro %h; exact absurd rfl h
  · ipureintro; intro h; cases h

/-- A non-nil `w.state`, from its parts. -/
theorem walStIn_intro (P : WalPbIn GF) (Mr : WalMarshal) (sp : Loc) (hs : HardStateM) (nil : Bool)
    (hn : sp ≠ null) : P.hsIn sp hs ∗ walStMarsh Mr sp hs ⊢ walStIn P Mr sp hs nil := by
  iintro ⟨#H, #M⟩
  unfold walStIn
  isplitr
  · iexact H
  isplitr
  · iintro %_; iexact M
  · ipureintro; intro _; exact hn

/-- A non-nil `w.state` under any nil flag. -/
theorem walStIn_set (P : WalPbIn GF) (Mr : WalMarshal) (sp : Loc) (hs : HardStateM) (b b' : Bool)
    (hn : sp ≠ null) : walStIn P Mr sp hs b ⊢ walStIn P Mr sp hs b' := by
  iintro #H
  unfold walStIn
  icases H with ⟨#H1, #H2, -⟩
  iframe H1 H2
  ipureintro; intro _; exact hn

/-- What a non-nil `w.state` gives. -/
theorem walStIn_nn (P : WalPbIn GF) (Mr : WalMarshal) (sp : Loc) (hs : HardStateM) :
    walStIn P Mr sp hs false ⊢ ⌜sp ≠ null⌝ ∗ P.hsIn sp hs ∗ walStMarsh Mr sp hs := by
  iintro #H
  unfold walStIn
  icases H with ⟨#H1, #H2, %H3⟩
  have hn := H3 rfl
  isplitr
  · ipureintro; exact hn
  iframe H1
  iapply H2; ipureintro; exact hn

/-- **`w.drop`, the drop a write-mode `ReadAll` left pending** (R3-38, `notes/axiom-review/r3-38-marker-contract.md`
§9; S/wal.go:850-854): `none`, nil (every handle but `ReadAll`'s, which `RecordSnapshotDrop`, `Save`,
`SaveSnapshot` and `cut` clear); `some hs`, a non-nil `HardState` (`proto.Clone(state)`) holding `hs` that
marshals to its encoding (`RecordSnapshotDrop` writes it). -/
def walDropPend [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
    (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) : Option HardStateM → IProp GF
  | none => iprop(structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc))
  | some hs => iprop(∃ p : Loc, structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ p ∗
      ⌜p ≠ null⌝ ∗ P.hsIn p hs ∗ walStMarsh Mr p hs)

/-- **A handle's receipts and its pending drop cleared** (`walOpenWF`'s last conjunct). -/
def walRcp [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
    (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (n : Nat) : IProp GF :=
  iprop(⧗ n ∗ walDropPend P Mr w none)

/-- `walRcp` unfolded: the receipts and `w.drop`'s nil. -/
theorem walRcp_iff [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
    (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (n : Nat) :
    walRcp P Mr w n ⊣⊢
      ⧗ n ∗ structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"drop" w ↦ (null : Loc) :=
  .rfl

end st

section handle
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [W : WalGS GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [ioutil_sem : go_etcd_io.etcd.pkg.v3.ioutil.Assumptions]

/-- **The tail's writer state after accepting `out`** (`W` of the tail's `io.writerStreamP`, see
the file header): the file `f` (fd `fd` of inode `i`, with write access: `Create` opens it
write-only, `ReadAll` read-write), its offset at `o0 + |out|`, the program's halves of the tail's `OsMeta` (of size `sz`) and bytes, the handle's key to its tail
record `γ` in `dir`, and its half of the record: history `H`, metadata `md`, cuts, write position
`o0 + |out|`, inode `i`, no write in flight; and what the program knows of the tail's `OsMeta`
(`TailMeta`: all its bytes, no mappings, its zeros past the size), the size below `2^62` (the
model's `Write` bound: whoever builds it, `Create` and `ReadAll`, knows the size, at most
ext4's `s_maxbytes`), the fd open, and no window open or its least crash size at most the write
position (`LoWr`). With `tm := TailMetaW`, the tail in a resize window (`cut`'s truncate until its
fdatasync). -/
def walTailW (f : Loc) (fd : w64) (name : GoString) (dir : GoString) (γ : GName) (i : Ino)
    (H : List (WalOpG WalEnt)) (md : List w8) (cuts : List Nat) (o0 sz : Nat) (out : List w8)
    (tm : Fs.OsMeta → List Fs.ByteG → Prop := TailMeta) : IProp GF :=
  letI := walAllG (W := W)
  iprop(os.ownFile f fd name (DFrac.own 1) ∗ (∃ (rd : Bool) (lo lk : Option Bool), osFd fd (DFrac.own 1) ⟨i, rd, true, lo, lk⟩ ∗
    fdLocksW fd ⟨i, rd, true, lo, lk⟩) ∗
    os.ownOff f (W64 (o0 + out.length)) ∗ walTailKey (W := W) dir γ ∗
    ∃ (m : OsMeta) (bs : List ByteG),
    osMeta i (DFrac.own (1 : Qp).half) m ∗ osBytes i 0 (DFrac.own (1 : Qp).half) bs ∗
    ⌜m.size = sz ∧ tm m bs ∧ sz < 2 ^ 62 ∧ 0 ≤ fd.toInt ∧ LoWr m (o0 + out.length)⌝ ∗
    ghostVar γ (1 : Qp).half ((H, md, cuts, o0 + out.length, i, none) : TailG))

/-- **The pipeline `w.fp` of the WAL in `dir`** (`Pipe.lean`), the handle having taken at most `k`
files from it (`WalHS.pc`):
the pipeline (over the directory's inode `j`, the handle's `walDirH`'s; roots `R`, path fraction `dq`,
file size `sz`), the
caller's token after `n ≤ k` files received, and the claim on the name the next `Open` hands back
(`pipeTmp (n + 1)`: the name of the file received last, renamed away by its cut); `fp` non-nil
(`Close` tests it, S/wal.go:1057); the pipeline's roots are the ghost names' (`W.roots`, the invariant's
by `walInv_roots`: `Close` merges the pipeline's quarter of the call permission with the client's under
one key). -/
def walPipeH (fp : Loc) (dir : GoString) (j : Ino) (k : Nat)
    (pp : Roots → DFrac → Prop := fun _ _ => True) : IProp GF :=
  iprop(∃ (γ : PipeNames) (R : Roots) (dq : DFrac) (sz : w64) (n : Nat),
    isFilePipe fp γ R dir dq j sz ∗ pipeMain γ n ∗ tmpClaim j (pipeTmp (n + 1)) ∗ ⌜n ≤ k ∧ pp R dq⌝ ∗
      ⌜fp ≠ null⌝ ∗ ⌜R = W.roots⌝)

/-- A WAL segment's file name: a `.wal` name (`walFileName sq ix`) under some directory `pd` (Go's
`f.Name()` keeps the path the file was opened at), so `parseWALName(filepath.Base(nm))` succeeds
(`ReleaseLockTo`'s name loop: `baseModel_child_walFileName`, `scanWalName_walFileName`). -/
def walSegName (nm : GoString) : Prop :=
  ∃ (pd : GoString) (sq ix : Nat), nm = child pd (walFileName sq ix)

/-- A non-tail lock: a `*fileutil.LockedFile` (`fileutil.lockedFile`, what `fileutil.LockFile`
returns) and its open file, whole, its name satisfying `np` (the handle's: a segment's name,
`walSegName`; `walOpening`'s closing loop, `walTie_locks`, needs none). -/
def walLockH (lf : Loc) (np : GoString → Prop := walSegName) : IProp GF :=
  iprop(∃ (f : Loc) (fd : w64) (nm : GoString) (d : OsFd),
    fileutil.lockedFile lf f ∗ os.ownFile f fd nm (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗
      fdLocks fd d ∗ ⌜np nm⌝)

/-- **A non-tail lock, on the segment named `bn` of inode `i`** (unit `locks`, session 5): `walLockH`
with the file's name `child pd bn` (Go's `f.Name()`, the path the segment was opened at; `bn` its base
name, the directory's entry), the description on `i`, and an exclusive lock held (`LockFile`/`TryLockFile`'s
success, `lkFd_lk`): what the purge law needs (`fdLocks_excl`). -/
def walLockHI (lf : Loc) (bn : GoString) (i : Ino) : IProp GF :=
  iprop(∃ (f : Loc) (fd : w64) (pd : GoString) (d : OsFd),
    fileutil.lockedFile lf f ∗ os.ownFile f fd (child pd bn) (DFrac.own 1) ∗ osFd fd (DFrac.own 1) d ∗
      fdLocks fd d ∗ ⌜walSegName (child pd bn) ∧ d.ino = i ∧ ∃ k, d.lk k = some true⌝)

theorem walLockHI_H (lf : Loc) (bn : GoString) (i : Ino) : walLockHI (GF := GF) lf bn i ⊢ walLockH lf := by
  unfold walLockHI walLockH
  iintro ⟨%f, %fd, %pd, %d, Hl, Hf, Hfd, Hk, %h⟩
  iexists f, fd, child pd bn, d
  iframe Hl Hf Hfd Hk
  ipureintro; exact h.1

theorem walLocksHI_H (lfs : List Loc) (ls : List (GoString × Ino)) :
    ([∗list] lf; l ∈ lfs; ls, walLockHI (GF := GF) lf l.1 l.2) ⊢ [∗list] lf ∈ lfs, walLockH (GF := GF) lf := by
  induction lfs generalizing ls with
  | nil =>
    iintro -
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    iempintro
  | cons x xs ih =>
    cases ls with
    | nil =>
      iintro H
      ihave %h := BigSepL2.bigSepL2_length $$ H
      simp at h
    | cons l ls =>
      iintro ⟨Hx, Hxs⟩
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      isplitl [Hx]
      · iapply walLockHI_H $$ Hx
      · iapply ih $$ Hxs

/-- **The handle's locked range** (unit `locks`, session 5; the handle's half of the tie, the invariant's
being `walLksAuth`'s `b ≤ unl`): over the directory's names `hj`, the cuts, the tail's `.wal` name `nm0`, the
non-tail locks' base names and inodes `ls` (oldest first) and the registered position `b`: the locked
segments are the last ones by sequence (the tail's sequence is the number of cuts, the non-tail locks' the
`|ls|` before it, each lock's name at its inode), every other `.wal` name has a smaller sequence, and the first
locked segment starts at or before `b` (so every segment not locked ends at or before `b`). -/
def LkRel (hj : NamesH) (cuts : List Nat) (nm0 : GoString) (ls : List (GoString × Ino)) (b : Nat) : Prop :=
  ls.length ≤ cuts.length ∧ cuts.length < 2 ^ 64 ∧ (∃ ix, nm0 = walFileName cuts.length ix) ∧
  (∀ k l, ls[k]? = some l → hj.cur !! l.1 = some (.file l.2) ∧
    ∃ ix, l.1 = walFileName (cuts.length - ls.length + k) ix) ∧
  (∀ nm n, hj.cur !! nm = some n → walNameP nm = true → nm ≠ nm0 → nm ∉ ls.map (·.1) →
    ∃ sq ix, nm = walFileName sq ix ∧ sq < cuts.length - ls.length) ∧
  segStart cuts (cuts.length - ls.length) ≤ b

/-- **The handle's locks and its registered range** (in `walDirH`): the lock holder's half of the tails'
authority with `dir`'s tail registered (`γt`) and its locked range registered (`b`), the non-tail locks
(`lfs`, `walLockHI`), and `LkRel`. -/
def walDirLks (dir : GoString) (hj : NamesH) (nm0 : GoString) (lfs : List Loc) (cuts : List Nat) :
    IProp GF :=
  iprop(∃ (γt : GName) (b : Nat) (ls : List (GoString × Ino)),
    walTailsFrag (W := W) (<[dir := γt]> (∅ : GMap GoString GName)) (<[dir := b]> (∅ : GMap GoString Nat)) ∗
    ([∗list] lf; l ∈ lfs; ls, walLockHI lf l.1 l.2) ∗ ⌜LkRel hj cuts nm0 ls b⌝)

/-- **The lock holder's names record, carried by a handle** (P6b fix A, loans; ledger 2026-11-25, "loans
carried in the handles"): the ghost variable's half `walNamesFragS ⟨nf, none, Lh⟩`; with no registration
pending (`nf = none`), `Lh` lists the handle's loans of the WAL's name `nm` (`dir = r'/nm`), one per fraction
of `qs` (the paths to `dir` the handle holds: its own and its pipeline's), which `Close` returns
(`walInv_dirPathRetDL`) before it gives the lock token back; with one pending (`Create` before naming), no
loan. -/
def walHLoans (dir : GoString) (nf : Option GoString) (qs : List Qp) : IProp GF :=
  iprop(∃ Lh : List (GoString × Qp), walNamesFragS (W := W) ⟨nf, none, Lh⟩ ∗
    ⌜(nf = none → ∃ r' nm, InArea r' dir nm ∧ Lh = qs.map (fun q => (nm, q))) ∧
      (nf ≠ none → Lh = [])⌝)

/-- A handle's record with a registration pending is `walNamesFrag`. -/
theorem walHLoans_some (dir d : GoString) (qs : List Qp) :
    walHLoans (W := W) dir (some d) qs ⊣⊢ walNamesFrag (W := W) (some d) := by
  unfold walHLoans
  constructor
  · iintro ⟨%Lh, Hf, %h⟩
    have hL : Lh = [] := h.2 (by simp)
    subst hL
    iexact Hf
  · iintro Hf
    iexists []
    iframe Hf
    ipureintro; exact ⟨(nomatch ·), fun _ => rfl⟩

/-- **The handle's share of its WAL directory `j`** (W2's `cut`, its rename; the directory-claim map,
`notes/wal-fsext-plan.md`, W1 log, seventh session): the directory's key `walDirKey dir j X` (the
invariant holds the claim `(j, .except X, hj)` once, `DirKeysOk`), the program's half of that claim
(the claim changes only with both halves, so `hj` is the directory as it is), a fraction of the
directory's path and the shared invariant of its roots (the ghost names' roots `W.roots`, so that
`Close` merges the quarters under one key), a quarter of the call permission (the file
pipeline holds another, the client the half left: ledger 2026-11-14), the directory's open fd `dfd` (`w.dirFile`, which `cut`
fsyncs: `os.File.Sync.specDirS`), and the tail's name: the `.wal` name `nm0` holding the tail's
inode `ino`, the tail file's name `child pd nm0` for some parent path `pd` (`dir`, or `dir.tmp` for
`Create`'s segment, opened before the rename: Go's `f.Name()` keeps the path it was opened at; W4 log,
twenty-third session; `w.seq()` parses only its base: `walFileName sq ix`, its
sequence below `2^63 + k`, `k` the files the handle's pipeline has handed over (`WalHS.pc`): each `cut`
increments both, so with `cut.spec`'s `pc + 2 < 2^63` the incremented sequence does not wrap; a
producer at `k = 0` gives a sequence below `2^63`), the largest `.wal` name of the directory (the
invariant's: the last segment's, `WalAbsD.names`; stable while the handle holds half the claim). The
claim leaves out the pipeline's names (`walTmps ⊆ X`: the pipeline holds their claims) and no `.wal`
name (`DirKeysOk`'s: `cut`'s rename target is in the claim, `os.Rename.specFileSnc`'s `N'.Mem bt`);
the WAL is named (`walNamed`, persistent: `walCut_osAUnc`'s `walCutP` takes it); the record of what
the handle holds out of the parked state (`walOutFrag`: the tail, the directory's claim, the
pipeline's names; W1 log, tenth session); the lock holder's half of the tails' authority, with this
WAL's tail registered (`walTailsFrag`, W1 log, eleventh session), and no name registration pending
(`walNamesFrag none`): what `Close` needs to give the lock token back (`walLockedTok_unlock`; W10,
W7-W12 log, fourth session; `Create` and `ReadAll` establish them when they return the handle).
`nmd` is the naming fact (`walHandleIn`'s default: `walNamed dir h.inc`, the handle's incarnation); `emp` in the handle before naming
(`walOpenWFU`: `Create` between its commit and the parent's fsync). -/
def walDirH (dir : GoString) (i : Nat) (j : Ino) (dfd : w64) (ino : Ino) (name : GoString) (k : Nat)
    (lfs : List Loc) (cuts : List Nat) (qp : Qp)
    (nmd : Roots → Qp → IProp GF) (nf : Option GoString := none) :
    IProp GF :=
  iprop(∃ (R : Roots) (q : Qp) (X : List GoString) (hj : NamesH) (nm0 : GoString) (ph : DirPhS),
    walDirKey (W := W) dir i j X ∗ osNames j (.except X) (DFrac.own (1 : Qp).half) hj ∗
    osPathS R dir (DFrac.own q) j ∗ osSharedInv R ∗ ⌜R = W.roots⌝ ∗ osCallPerm (callKey R dir) (1 : Qp).half.half ∗
    osDirFdS dfd j ph ∗
    nmd R q ∗ walOutFrag (W := W) ⟨[ino], [(j, .except X)], [dir]⟩ ∗
    walDirLks (W := W) dir hj nm0 lfs cuts ∗
    walHLoans (W := W) dir nf [q, qp] ∗
    ⌜walNameP nm0 = true ∧ hj.cur !! nm0 = some (.file ino) ∧ (∃ pd, name = child pd nm0) ∧
      (∀ t ∈ walTmps, t ∈ X) ∧ (∀ b ∈ X, walNameP b = false) ∧
      (∃ sq ix : Nat, nm0 = walFileName sq ix ∧ sq < 2 ^ 63 + k) ∧
      ∀ b n, hj.cur !! b = some n → walNameP b = true → b = nm0 ∨ go.GoStringLt b nm0⌝)

/-- **The open WAL `w` of `dir`, in the state `h`** (see the file header). The metadata slice is
non-nil (`recBytes … (some md)`: `cut` encodes it as a record's data, present, `recOf`; `Create`
takes it non-nil). The pure facts: the
stream split, the tail's offset inside its size (both below ext4's maximum offset, `Seek`'s), and
the indices `enti`/`snapi` bounding every index of the history (`cut` names the next segment
`max(enti, snapi) + 1`, above `walLastIdx`, without wrapping): the bound on `walLastIdx` only of a
handle with every record encoded (`rest = 0`: `saveEntry` sets `w.enti` to each entry's index in
turn, S/wal.go:1086), the one on the snapshot records (`walMaxSnapIdx ≤ snapi`) always (`Save`
needs it when its entries go back below an earlier snapshot record). The encoder non-nil (`sync`
tests it, S/wal.go:968). With `tm := TailMetaW`, the tail in a resize window (`cut` between its
truncate and its fdatasync, `WAL.sync.specCut`). -/
def walHandleIn (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (h : WalHS)
    (tm : Fs.OsMeta → List Fs.ByteG → Prop := TailMeta)
    (nmd : Loc → Roots → Qp → IProp GF := fun _ _ _ => walNamed (W := W) dir h.inc)
    (nf : Option GoString := none) (pp : Roots → DFrac → Prop := fun _ _ => True) : IProp GF :=
  letI := walAllG (W := W)
  iprop(∃ (lg df sp e fp lt f : Loc) (mds locks : GoSlice) (lfs : List Loc) (fd dfd : w64)
      (name dnm : GoString) (j : Ino) (rc : GoFunc),
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"lg" w ↦ lg ∗ zapLoggerOk lg ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"dir" w ↦ dir ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"dirFile" w ↦ df ∗
    os.ownFile df dfd dnm (DFrac.own 1) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"metadata" w ↦ mds ∗
    recBytes mds (some h.md) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"state" w ↦ sp ∗
    walStIn P Mr sp h.st h.stNil ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"decoder" w ↦ GoInterface.nil ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"readClose" w ↦ rc ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"unsafeNoSync" w ↦ false ∗
    (∃ γm, sync.isMutex γm (structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"mu" w)
      (BI.pure True : IProp GF)) ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"enti" w ↦ h.enti ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"snapi" w ↦ h.snapi ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"encoder" w ↦ e ∗ ⌜e ≠ null⌝ ∗
    ownEncoder e (wal.fileWi f) (h.crc Mr) h.pend ∗
    walTailW (W := W) f fd name dir h.γ h.ino h.H h.md h.cuts h.o0 h.sz h.out tm ∗
    walDirH (W := W) dir h.inc j dfd h.ino name h.pc lfs.dropLast h.cuts h.qp (nmd f) nf ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"locks" w ↦ locks ∗
    locks ↦* lfs ∗ ownSliceCap Loc locks (DFrac.own 1) ∗ ⌜lfs.getLast? = some lt⌝ ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"snapBefore" w ↦□ (null : Loc) ∗
    fileutil.lockedFile lt f ∗
    structFieldRef go_etcd_io.etcd.server.v3.storage.wal.WAL go!"fp" w ↦ fp ∗ walPipeH fp dir j h.pc (fun R dq => pp R dq ∧ dq = DFrac.own h.qp) ∗
    encEnv ∗ walCrcTable ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗
    walOpenWI (W := W) w dir h.inc ∗
    ⌜WalHS.Split Mr h ∧ 0 ≤ fd.toInt ∧ h.o0 + h.out.length ≤ h.sz ∧ h.sz ≤ 0xffffffff000 ∧
      ((h.rest = 0 → walLastIdx (h.H.map WalOpG.toM) ≤ max (uint.nat h.enti) (uint.nat h.snapi)) ∧
        walMaxSnapIdx (h.H.map WalOpG.toM) ≤ uint.nat h.snapi) ∧
      max (uint.nat h.enti) (uint.nat h.snapi) + 1 < 2 ^ 64⌝)

/-- **`w` is the WAL opened in `dir`, ready to append, its history `H`** (the specs' handle;
sealed): quiescent (`WalHS.Done`). The history is the program's copy's (`walDiskAt dir d` has `d.H = H`, the update of
`Save` moves both). The metadata below `2 ^ 41` bytes (`cut`'s header records, `cut.spec`'s `2 ^ 42` with
`walAreaOk`'s bound on the hard state's encoding; ledger 2026-11-14): fixed at `Create`, whose premise it is
(the server's metadata is a small protobuf), and the same for every handle of the WAL (`ReadAll`'s).
The tail's resize window may be open (`TailMetaW`: a `Save` that wrote past the preallocated size and did not
sync, W6 log, thirteenth session). No bound on the stream's end (withdrawn 2026-11-14, `wal-maxb14`): the
tail's written bytes stay below ext4's `s_maxbytes` by the writes' success (`fsExt`'s `maxBytes`), which
is `walHandleIn`'s `o0 + |out| ≤ sz ≤ 0xffffffff000`, and the pending ones are at most the page writer's
buffer. -/
@[no_expose] def walOpenWF (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) :
    IProp GF :=
  iprop(∃ h : WalHS, walHandleIn (W := W) P Mr w dir h TailMetaW ∗ ⌜h.Done⌝ ∗ ⌜h.md.length < 2 ^ 41⌝ ∗
    walRcp P Mr w h.pc)

/-- **`walOpenWF` at the incarnation `i`** (P6b, `notes/wal-p6b-design.md`): the handle's state's
`inc` is `i` (`Create.spec`'s post: the view's incarnation). Sealed; `walOpenWFI_WF` forgets `i`. -/
@[no_expose] def walOpenWFI (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (i : Nat) :
    IProp GF :=
  iprop(∃ h : WalHS, walHandleIn (W := W) P Mr w dir h TailMetaW ∗ ⌜h.Done⌝ ∗ ⌜h.md.length < 2 ^ 41⌝ ∗
    ⌜h.inc = i⌝ ∗ walRcp P Mr w h.pc)

theorem walOpenWFI_WF (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (i : Nat) :
    walOpenWFI (W := W) P Mr w dir i ⊢ walOpenWF (W := W) P Mr w dir := by
  unfold walOpenWFI walOpenWF
  iintro ⟨%h, Hh, %hD, %hmd, -, Hr⟩
  iexists h
  iframe Hh Hr
  ipureintro; exact ⟨hD, hmd⟩

/-- `walOpenWFI` unfolded (for the package's proofs). -/
theorem walOpenWFI_iff (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (i : Nat) :
    walOpenWFI (W := W) P Mr w dir i ⊣⊢
      ∃ h : WalHS, walHandleIn (W := W) P Mr w dir h TailMetaW ∗ ⌜h.Done⌝ ∗ ⌜h.md.length < 2 ^ 41⌝ ∗
        ⌜h.inc = i⌝ ∗ walRcp P Mr w h.pc :=
  .rfl

theorem walOpenWF_WFI (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) :
    walOpenWF (W := W) P Mr w dir ⊢ ∃ i, walOpenWFI (W := W) P Mr w dir i := by
  unfold walOpenWFI walOpenWF
  iintro ⟨%h, Hh, %hD, %hmd, Hr⟩
  iexists h.inc, h
  iframe Hh Hr
  ipureintro; exact ⟨hD, hmd, rfl⟩

/-- **`walOpenWFI` with the drop `pd` pending** (R3-38, `notes/axiom-review/r3-38-marker-contract.md` §9-§10):
the handle a write-mode `ReadAll` returns, `w.drop` the drop it decided (`walDropPend`); `RecordSnapshotDrop`
clears it (`walOpenWFD_none`: with none pending, the handle). Sealed. -/
@[no_expose] def walOpenWFD (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (i : Nat)
    (pd : Option HardStateM) : IProp GF :=
  iprop(∃ h : WalHS, walHandleIn (W := W) P Mr w dir h TailMetaW ∗ ⌜h.Done⌝ ∗ ⌜h.md.length < 2 ^ 41⌝ ∗
    ⌜h.inc = i⌝ ∗ ⧗ h.pc ∗ walDropPend P Mr w pd)

/-- `walOpenWFD` unfolded (for the package's proofs). -/
theorem walOpenWFD_iff (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (i : Nat)
    (pd : Option HardStateM) :
    walOpenWFD (W := W) P Mr w dir i pd ⊣⊢
      ∃ h : WalHS, walHandleIn (W := W) P Mr w dir h TailMetaW ∗ ⌜h.Done⌝ ∗ ⌜h.md.length < 2 ^ 41⌝ ∗
        ⌜h.inc = i⌝ ∗ ⧗ h.pc ∗ walDropPend P Mr w pd :=
  .rfl

/-- **With no drop pending, the handle.** -/
theorem walOpenWFD_none (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (i : Nat) :
    walOpenWFD (W := W) P Mr w dir i none ⊣⊢ walOpenWFI (W := W) P Mr w dir i := by
  unfold walOpenWFD walOpenWFI walRcp
  exact .rfl

/-- **The handle before naming** (`Create` after its commit, W4 log, twenty-second session; ledger
2026-11-14, `renameWALPost`'s arm 2): `walOpenWF` but for the naming fact, and **the WAL's name not yet
registered** (`walDirH`'s `nf := some dir`: `Create`'s pending registration, `walNamesRes`'s `o`; design P
of `notes/wal-units/create.md`): the program's half of the name's claim is `Create`'s, but for the two
paths to `dir` it made with its spine law, the handle's (`walDirH`'s, roots `Rp`, fraction `qp`) and the
pipeline's (the same), **pinned** here so that `Close.spec` (state `unnamed`) gives them back and `Create`'s cleanup has
the whole half again for its rename; and the tail's `*os.File` pinned to `tf` (`Create`'s segment file,
whose deferred `f.Close()` runs after the cleanup: `Close.spec` (state `unnamed`) returns it, closed or open). The parent directory's fsync, its close, then the naming
(`walInv_named`) and the registration (`walInv_register`) are left (`walOpenWFU_seal`). Sealed; its laws
in `HandleUnnamed.lean`. -/
@[no_expose] def walOpenWFU (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (Rp : Roots)
    (qp : Qp) (tf : Loc) : IProp GF :=
  iprop(∃ h : WalHS, walHandleIn (W := W) P Mr w dir h TailMetaW
      (fun f R q => iprop(⌜f = tf ∧ R = Rp ∧ q = qp⌝))
      (some dir) (fun R dq => R = Rp ∧ dq = DFrac.own qp) ∗ ⌜h.Done⌝ ∗
    ⌜h.md.length < 2 ^ 41⌝ ∗ walRcp P Mr w h.pc)

/-- **`walOpenWFU` at the incarnation `i`** (the handle's state's `inc`): `Create`'s, sealed by
`walOpenWFUI_seal` into `walOpenWFI … i`; `walOpenWFUI_WFU` forgets `i` (the cleanup's `Close`). -/
@[no_expose] def walOpenWFUI (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (Rp : Roots)
    (qp : Qp) (tf : Loc) (i : Nat) : IProp GF :=
  iprop(∃ h : WalHS, walHandleIn (W := W) P Mr w dir h TailMetaW
      (fun f R q => iprop(⌜f = tf ∧ R = Rp ∧ q = qp⌝))
      (some dir) (fun R dq => R = Rp ∧ dq = DFrac.own qp) ∗ ⌜h.Done⌝ ∗
    ⌜h.md.length < 2 ^ 41⌝ ∗ ⌜h.inc = i⌝ ∗ walRcp P Mr w h.pc)

theorem walOpenWFUI_WFU (P : WalPbIn GF) (Mr : WalMarshal) (w : Loc) (dir : GoString) (Rp : Roots)
    (qp : Qp) (tf : Loc) (i : Nat) :
    walOpenWFUI (W := W) P Mr w dir Rp qp tf i ⊢ walOpenWFU (W := W) P Mr w dir Rp qp tf := by
  unfold walOpenWFUI walOpenWFU
  iintro ⟨%h, Hh, %hD, %hmd, -, Hr⟩
  iexists h
  iframe Hh Hr
  ipureintro; exact ⟨hD, hmd⟩

/-- **The cuts budget** (`notes/bounds-plan.md`: the counter's owner turns the global receipt bound into
its bound): with the area's `ReceiptBoundLe GF (2 ^ 62)`, `⧗ (pc + 1)` (the handle's `⧗ pc` and the receipt
of a step of the `Save` about to cut) bounds the pipeline's count as `cut` needs (`cut.spec`'s
`pc + 2 < 2 ^ 63`). -/
theorem walPc_bound (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) (n : Nat) :
    ⊢@{IProp GF} walAreaOk C Mr R jr r -∗ ⧗ (n + 1) -∗ ⌜n + 2 < 2 ^ 63⌝ := by
  iintro #Harea Hr
  unfold walAreaOk
  icases Harea with ⟨-, -, -, %hb, -⟩
  ihave %hl := receipt_lt (n + 1) $$ Hr
  ipureintro
  have := hb.receiptBound_le
  omega

end handle

end WalFs
end EtcdGrove
end Perennial

end
