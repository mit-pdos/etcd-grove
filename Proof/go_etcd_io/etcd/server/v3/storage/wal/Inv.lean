/- Lean-first (no Rocq counterpart).

# The WAL invariant over `fsExt` (`notes/wal-fsext-plan.md`, §2.1-§2.2; W1)

`walInv C Mr R jr r`: the invariant of the WAL area `r` (the directory of inode `jr` under the
roots `R`), in the tree's shared mode (`notes/wal-fsext-i2-design.md`). It holds:

* the real WAL state `s` and the ghost state's authorities (`walGhost s`, `Ghost.lean`);
* each WAL's layout (`WalLay`, `Abs.lean`), the halves of the WAL's name claims (`osNames`, I2: of
  each WAL directory's names, and of the area's names the WALs sit at) with the commit lower bound
  `n` of the generation's tree (`osCommitLb n`, I1), each named segment's halves (`segRes`);
* the static relation (`WalAbsD`) and the crash condition (`CrashOk`) of every WAL;
* that a directory of the area with no WAL has none after any crash its claims allow (`AbsentOk`),
  and that a durable directory (`dirDurable`) resolves after any crash (`DirsOk`);
* `Create`'s framed part (`WalsCreateOk`, W4): a claim of the area holds every WAL name; and the
  creating map's authority (`walCreatingAuth`, `CreatingOk`): each `Create` in progress's area claim,
  among the invariant's (the program's `walCreating` token names it); and that a WAL name with no WAL
  is absent, now and after every crash (`AbsentNone`), and the durable directories resolve through no
  name of the area a WAL function changes (`DirsAvoid`).

W2 (`Cut.lean`): the WAL directory's claim leaves out the pipeline's names (`WalDirClaim`, the
`N.tmp` claims are the pipeline's) and is coherent; the crash condition may carry the layout before
a cut's rename not yet made durable (`CrashOkW`).

W6 (`Save`, the tail's writes): a segment may have a write in flight (`SegFl`: its `pwTok` and
the bytes around it in place of the segment's halves, as `cfInv`'s `invRes`,
Proof/os/CrashFile.lean), the layout then holding the segment as the write announced it
(`SegFl.Ok`: the token's `OsMeta`, the bytes with the write's candidates added), so that the static
relation and the crash condition are unchanged; and each WAL with an open handle shares with it
its tail (`walTailsRes`: the history, metadata, cuts, write position and tail inode, half each;
past the frames found at the generation's start the tail is zeros, F-Z; the larger of the synced
offset and that end is a record boundary, `TailBound`).

A write may extend the tail past its size (a `Save` crossing the preallocated size, `sync`'s flush
after `cut`'s truncate): the layout's `OsMeta` then keeps the candidates the write announced past the
size (`wrMeta`, `pwTail`-shaped), which the token's `OsMeta` forgot and a crash may keep (W6 log,
fifteenth session).

**Not yet here**: `Create`'s `dir.tmp`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Ghost
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Abs
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TailTorn
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Cut
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.TmpClaim
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.HistFo
public import GooseLang.Ext.Fs.TreeShared
public import Proof.os.CrashFile

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

/-- The WAL invariant's namespace. -/
def walN : Namespace := nroot .@ "walfs"

section pure
variable [GooseExts]

/-- The name of the WAL directory `dir` in the area `r` (`dir = r/nm`). -/
def InArea (r dir nm : GoString) : Prop := walNameOk nm ∧ dir = r ++ go!"/" ++ nm

/-- **A directory of the area with no WAL has none after a crash**: its name in the area holds no
directory with a `.wal` file, in every tree the claims allow. -/
def AbsentOk (s : AbsDiskState) (jr : Ino) (cl : List Claim) (n : Nat) : Prop :=
  ∀ dir nm, InArea s.area dir nm → s.wal !! dir = none → ∀ m', RegionCrashed cl n m' →
    ∀ J, m'.entry jr nm = some (.dir J) → walInos (entsOf m' J) = []

/-- **A durable directory resolves after a crash.** -/
def DirsOk (R : Roots) (s : AbsDiskState) (cl : List Claim) (n : Nat) : Prop :=
  ∀ dd, s.dirs !! dd = some () → ∀ m', RegionCrashed cl n m' →
    ∃ J, lookupH R (m', []) dd = some (.dir J)

/-- All the segments of the layouts: the named ones, and those removed since the last sync of their
directory (`WalLay.pg`, which a crash may bring back: unit `locks`, session 7). -/
def segsAll (Ls : GMap GoString WalLay) : List SegG := (toList Ls).flatMap (fun kv => kv.2.pg ++ kv.2.segs)

/-- **What the invariant says of the WALs** (pure): each WAL of `s` has a layout, its directory at
its name in the area, its directory's claim among `cl` (`WalDirClaim`) with the static relation
over the directory's names, and its crash condition, stated on the layout as of the directory's last
sync (`WalFullOk`: the segments removed since put back). -/
def WalsOk (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (s : AbsDiskState)
    (Ls : GMap GoString WalLay) (cl : List Claim) (n : Nat) : Prop :=
  (∀ dir d, s.wal !! dir = some d → ∃ lay nm hj, Ls !! dir = some lay ∧ InArea s.area dir nm ∧
    lay.jr = jr ∧ lay.nm = nm ∧ WalDirClaim lay.j hj cl ∧
    WalAbsD C Mr d lay hj.cur ∧ WalFullOk C Mr d lay cl n) ∧
  (∀ dir, s.wal !! dir = none → Ls !! dir = none) ∧
  ((segsAll Ls).map (·.ino)).Nodup ∧ (∀ g ∈ segsAll Ls, g.om.cut = none) ∧
  AbsentOk s jr cl n ∧ DirsOk R s cl n

/-- **A change in flight on a segment** (W6; I3b): its token `t` and change number `n`, and the
segment's `OsMeta` `m` and bytes `bs` before it; a write (`rz = none`, `wp_osPWriteStart`'s: its
offset `off` and data), or a resize to `tg` (`rz = some (tr, tg)`, `wp_osResizeStart`'s: `ftruncate`
if `tr`, else `fallocate`'s growth; `off` and `data` unused, `[]` by convention). -/
structure SegFl where
  t : Nat
  off : Nat
  data : List w8
  n : Nat
  m : OsMeta
  bs : List ByteG
  rz : Option (Bool × Nat) := none

instance SegFl.countable : Pos.Countable SegFl :=
  Pos.Countable.ofInjective
    (fun fl => Pos.Countable.encode (fl.t, fl.off, fl.data, fl.n, fl.m, fl.bs, fl.rz))
    (fun a b h => by
      have h := Pos.encode_inj h
      cases a; cases b; simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h; subst h1 h2 h3 h4 h5 h6 h7; rfl)

/-- **The `OsMeta` of a segment with a write in flight, as the layout holds it** (W6, fifteenth
session): the token's (`cfMeta`: `m` with `[off, off + |data|)` announced), and of each byte it
announced past the size, the candidates `m` knew (`OsMeta.pc`) then the data's byte stamped `n`
(`pwTail`, as `wp_osPWriteFinishK true` leaves them), which the token's `OsMeta` forgot and a crash
may keep (`crashRestAt_take_tok`'s last fact, from the state's `tok_cand`). A write inside the size
announces nothing past it: then the token's (`wrMeta_in`). -/
def wrMeta (m : OsMeta) (off : Nat) (data : List w8) (n : Nat) : OsMeta :=
  { cfMeta m off data.length with tc := pwTail m off data n }

/-- A write inside the size: the layout's `OsMeta` is the token's. -/
theorem wrMeta_in {m : OsMeta} {off : Nat} {data : List w8} {n : Nat}
    (hin : off + data.length ≤ m.size) : wrMeta m off data n = cfMeta m off data.length := by
  have htc : pwTail m off data n = (cfMeta m off data.length).tc := by
    apply GMap.ext; intro b
    show pwTail m off data n !! b = (cfMeta m off data.length).tc !! b
    rw [pwTail_lookup]
    unfold cfMeta
    rw [announce_tc]
    by_cases hr : inRange off (off + data.length) b = true
    · have hr' := hr
      simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hr'
      rw [if_pos hr, if_neg (by omega), if_pos (by simp [inRange]; omega)]
    · rw [if_neg hr, if_neg (by simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢; omega)]
  unfold wrMeta; rw [htc]

@[simp] theorem wrMeta_size (m : OsMeta) (off : Nat) (data : List w8) (n : Nat) :
    (wrMeta m off data n).size = m.size := by simp [wrMeta, cfMeta]
@[simp] theorem wrMeta_lo (m : OsMeta) (off : Nat) (data : List w8) (n : Nat) :
    (wrMeta m off data n).lo = (cfMeta m off data.length).lo := rfl
@[simp] theorem wrMeta_hi (m : OsMeta) (off : Nat) (data : List w8) (n : Nat) :
    (wrMeta m off data n).hi = (cfMeta m off data.length).hi := rfl
@[simp] theorem wrMeta_zf (m : OsMeta) (off : Nat) (data : List w8) (n : Nat) :
    (wrMeta m off data n).zf = (cfMeta m off data.length).zf := rfl
@[simp] theorem wrMeta_cut (m : OsMeta) (off : Nat) (data : List w8) (n : Nat) :
    (wrMeta m off data n).cut = m.cut := by simp [wrMeta, cfMeta]
@[simp] theorem wrMeta_rz (m : OsMeta) (off : Nat) (data : List w8) (n : Nat) :
    (wrMeta m off data n).rz = (cfMeta m off data.length).rz := rfl
@[simp] theorem wrMeta_maps (m : OsMeta) (off : Nat) (data : List w8) (n : Nat) :
    (wrMeta m off data n).maps = m.maps := by simp [wrMeta, cfMeta]

/-- **The segment `g` as the write in flight `fl` announced it**: the write starting inside the
segment (`pwrite` extends a file only from inside it, `pwTok`'s `off ≤ size`; it may pass the size:
a `Save` crossing the preallocated size), not empty; `g`'s `OsMeta` the token's with the candidates
announced past the size (`wrMeta`), its bytes `fl.bs` with the data's candidates added to the written
range below the size (`pwAnn`); and the write past the segment's first byte (`0 < fl.off`: the tail's writes come after its header
records, synced when the segment was named), so that the invariant keeps half of byte 0 of every
segment, idle or written to: a file the program holds byte 0 of wholly (a segment it creates) is
none of them (`laysResF_ino_ne`, `InvInos.lean`; the inode-clash gap of `Create`'s and `cut`'s
commits). -/
def SegFl.Ok (fl : SegFl) (g : SegG) : Prop :=
  fl.off ≤ fl.m.size ∧ fl.data ≠ [] ∧ fl.bs.length = fl.m.size ∧
  fl.m.cut = none ∧ g.om = wrMeta fl.m fl.off fl.data fl.n ∧
  g.bs = fl.bs.take (cfLo fl.m fl.off) ++
    pwAnn fl.data fl.n (cfRange fl.m fl.bs fl.off fl.data.length) ++
    fl.bs.drop (cfHi fl.m fl.off fl.data.length) ∧ 0 < fl.off

/-- **The `OsMeta` of a segment with a resize in flight, as the layout holds it** (I3b): the token's
(`TokInfo.meta`: `m` with `[min size tg, rsHi tr size tg)` announced, the target `tg`), and of each byte
it announced past the size, the candidates `m` knew (`OsMeta.pc`) then the zero stamped `n` (`rsTail` at
the old size), which the token's `OsMeta` forgot and a crash may keep (`crashRestAt_take_tok`'s last
fact, from the state's `tok_cand`): a growth's bytes past the old size, those a truncate's landing kept
in `tc`; and the resize's stamp `n` among the stamps known (`OsMeta.rz`, ghost only). -/
def rzMeta (tr : Bool) (m : OsMeta) (tg n : Nat) : OsMeta :=
  { m.announce (min m.size tg) (rsHi tr m.size tg) tg with
    tc := rsTail tr m tg m.size n [], rz := n :: m.rz }

/-- **The segment `g` as the resize in flight `fl` to `tg` (`ftruncate` if `tr`, else `fallocate`'s
growth) announced it** (I3b; `wp_osResizeStart`): `g`'s `OsMeta` the token's with the candidates past
the size (`rzMeta`), its bytes `fl.bs` with zero added as a
candidate of each byte cut off (`rsAnn`; none if it grows the file); the resize keeps byte 0
(`0 < min size tg`), so that the invariant keeps half of it, as `SegFl.Ok`'s `0 < fl.off`. -/
def SegFl.OkR (fl : SegFl) (tr : Bool) (tg : Nat) (g : SegG) : Prop :=
  fl.bs.length = fl.m.size ∧ fl.m.cut = none ∧
  g.om = rzMeta tr fl.m tg fl.n ∧
  g.bs = fl.bs.take (min fl.m.size tg) ++ rsAnn fl.n (fl.bs.drop (min fl.m.size tg)) ∧
  0 < min fl.m.size tg

/-- **What the program and the invariant share of an open handle's tail** (half each): the history,
the metadata, the cuts, the write position, the tail's inode, the write in flight on it if any. -/
abbrev TailG := List (WalOpG WalEnt) × List w8 × List Nat × Nat × Ino × Option SegFl

/-- The tail of the layout `lay` of the WAL `d` as `TailG`. -/
def tailG (d : WalDur) (lay : WalLay) (i : Ino) (fl : Option SegFl) : TailG :=
  (d.H, d.metadata, lay.cuts, lay.wr, i, fl)

/-- **F-Z, or nothing written past the start's frames** (I3b, `wal-tc15`): every registered tail's
fact in `walTailsRes`. A tail `ReadAll` registers after a crash has `wr = z0` and its `old` past `z0`
unknown (a torn frame); it is registered, not yet zeroed (`walPendTok`), until the fdatasync after
`ZeroToEnd` gives F-Z (`tailZeros_syncW0`). Every other registered tail has F-Z (`walLentRes`'s
`ZerosOk`), which the key's holder reads (`walLentRes_zeros`). -/
def TailZ0 (lay : WalLay) : Prop := TailZeros lay ∨ lay.wr = lay.z0

theorem TailZ0.of_zeros {lay : WalLay} (h : TailZeros lay) : TailZ0 lay := Or.inl h

/-- `TailPend` gives `TailZ0`. -/
theorem TailZ0.of_pend {lay : WalLay} (h : TailPend lay) : TailZ0 lay := Or.inr h.1

/-- **A tail whose frame at `wr` is the durable image's** (L4, `TailCrashRep.lean`; the W7-W12 log,
twelfth and thirteenth sessions): nothing written past the start's frames (`wr = z0`), and from `wr` on
each byte the segment may leave (`segBytesX`) lies within `old` and reads `old`'s byte as of the last
sync. Every exact tail with `wr = z0` has it (`WalAbsD.repOld`); a truncate at `wr` keeps it
(`repOld_rzCands`, `repOld_rzLand`). The lent registry records it for a tail registered, not yet zeroed
(`LentOk`), so that `Repair`'s truncate supply finds it at every attempt. -/
def RepOld (lay : WalLay) : Prop :=
  lay.wr = lay.z0 ∧ ∀ g, lay.segs.getLast? = some g → ∀ b, lay.wr ≤ b → b < (segBytesX g).length →
    b < lay.old.length ∧ valAt ((segBytesX g).getD b (0, [])).2 0 = lay.old.getD b 0

/-- `TailPend` is `RepOld` (P6 item 2). -/
theorem tailPend_iff_repOld {lay : WalLay} : TailPend lay ↔ RepOld lay := Iff.rfl

/-- **What a step of the tail knows of F-Z** by its right (`walTailKeyL`'s `ok`): F-Z by the key
(`none`); F-Z or `TailPend` lent (`some (k, false)`: by the key's holder, or a pending tail whose reader
stopped at `wr`, `walLentRes_pendStop`; `wal-tc17`, finding B); `TailZ0` registered, not yet zeroed
(`some (k, true)`), with F-Z or `RepOld` (the lent registry's, `LentOk`). -/
def TailZK : Option (Nat × Bool × List WalEnc.WalRec) → WalLay → Prop
  | some (_, true, _), lay => TailZ0 lay ∧ (TailZeros lay ∨ RepOld lay)
  | some (_, false, _), lay => TailZeros lay ∨ TailPend lay
  | none, lay => TailZeros lay

theorem TailZK.zeros {ok : Option (Nat × Bool × List WalEnc.WalRec)} {lay : WalLay} (hok : ∀ k p t, ok ≠ some (k, p, t))
    (h : TailZK ok lay) : TailZeros lay := by
  rcases ok with _ | ⟨k, p, t⟩
  · exact h
  · exact absurd rfl (hok k p t)

/-- F-Z or `TailPend`, unless registered, not yet zeroed. -/
theorem TailZK.zp {ok : Option (Nat × Bool × List WalEnc.WalRec)} {lay : WalLay} (hok : ∀ k t, ok ≠ some (k, true, t))
    (h : TailZK ok lay) : TailZeros lay ∨ TailPend lay := by
  rcases ok with _ | ⟨k, _ | _, t⟩
  · exact Or.inl h
  · exact h
  · exact absurd rfl (hok k t)

/-- **What a step of a tail registered, not yet zeroed, keeps** (the lent registry's `LentOk`; the W7-W12
log, thirteenth session): F-Z or `RepOld`; for a lent one (kind `false`), F-Z or `TailPend` (which is
`RepOld`, P6 item 2: a lent tail's step must keep it, as a registered one's); nothing for the key. -/
def TailRK : Option (Nat × Bool × List WalEnc.WalRec) → WalLay → Prop
  | some (_, true, _), lay => TailZeros lay ∨ RepOld lay
  | some (_, false, _), lay => TailZeros lay ∨ TailPend lay
  | none, _ => True

theorem TailZK.rk {ok : Option (Nat × Bool × List WalEnc.WalRec)} {lay : WalLay} (h : TailZK ok lay) : TailRK ok lay := by
  rcases ok with _ | ⟨k, _ | _, t⟩
  · trivial
  · exact h
  · exact h.2

theorem TailRK.of_ne {ok : Option (Nat × Bool × List WalEnc.WalRec)} {lay : WalLay} (h : ∀ k p t, ok ≠ some (k, p, t)) :
    TailRK ok lay := by
  rcases ok with _ | ⟨k, p, t⟩
  · trivial
  · exact absurd rfl (h k p t)

theorem TailZK.z0 {ok : Option (Nat × Bool × List WalEnc.WalRec)} {lay : WalLay} (h : TailZK ok lay) : TailZ0 lay := by
  rcases ok with _ | ⟨k, _ | _, t⟩
  · exact Or.inl h
  · exact h.elim Or.inl TailZ0.of_pend
  · exact h.1

/-- **The tail's record boundary** (W6): the larger of the synced offset and the end of the frames
found at the generation's start ends a record of the last segment's intended records. `z0` ends the
frames `ReadAll` found (0 for a segment this generation created); a tail's fdatasync comes after the
encoder's flush, at the end of the records encoded (`sync`'s commit re-establishes it from the
handle's `pend = []`; `cut`'s and `ReadAll`'s syncs end at a boundary too). The crash of an append
rests on it (`tail_decodeB`'s `hEb`, `TailCrashPure.lean`): a frame the reader accepts at a boundary
is the intended one. It depends on the WAL only through its history and metadata. -/
def TailBound (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  ∃ jE, jE ≤ ((segRecs C Mr d lay.cuts).getD lay.cuts.length []).length ∧
    (recFrames C (((segRecs C Mr d lay.cuts).getD lay.cuts.length []).take jE)).length =
      max lay.so lay.z0

theorem TailBound.congr {C : WalCodec} {Mr : WalMarshal} {d d' : WalDur} {lay : WalLay}
    (hH : d'.H = d.H) (hmd : d'.metadata = d.metadata) (h : TailBound C Mr d lay) :
    TailBound C Mr d' lay := by
  have e : segRecs C Mr d' lay.cuts = segRecs C Mr d lay.cuts := by
    simp [segRecs, histM, hH, hmd]
  unfold TailBound; rw [e]; exact h

/-- **A change in flight only on a registered tail** (`walTailsRes`'s pure part): a segment with a
change in flight (`F`) is the last segment of a WAL whose open handle has a tail record (`T`). A change
starts only through the tail's access (`walInvBody_tail`, `TailAcc.lean`), which needs the tail's key.
With the program's half of the tails' authority empty (`walTailsFrag ∅`, the lock token's: no tail
registered), no change is in flight (`walTailsRes_none`), so a holder of what is out with no tail
record can put back every segment it took, the WAL's last one too. -/
def TailsOnly {G : Type} (T : GMap GoString G) (Ls : GMap GoString WalLay) (F : GMap Ino SegFl) : Prop :=
  ∀ i, F !! i ≠ none → ∃ dir γ lay g, T !! dir = some γ ∧ Ls !! dir = some lay ∧
    lay.segs.getLast? = some g ∧ g.ino = i

theorem TailsOnly.none_of_empty {G : Type} {Ls : GMap GoString WalLay} {F : GMap Ino SegFl}
    (h : TailsOnly (∅ : GMap GoString G) Ls F) : ∀ i, F !! i = none := by
  intro i
  refine Classical.byContradiction fun hi => ?_
  obtain ⟨dir, γ, -, -, hT, -⟩ := h i hi
  simp at hT

/-- Fewer changes in flight, the layouts and tails unchanged. -/
theorem TailsOnly.mono_F {G : Type} {T : GMap GoString G} {Ls : GMap GoString WalLay}
    {F F' : GMap Ino SegFl} (h : TailsOnly T Ls F) (hF : ∀ i, F' !! i ≠ none → F !! i ≠ none) :
    TailsOnly T Ls F' := fun i hi => h i (hF i hi)

/-- **A registered WAL's layout replaced** (its tail's steps, a cut): the changes in flight are on its
new last segment `g` or were in flight before off its old last segment `g0`. -/
theorem TailsOnly.insert {G : Type} {T : GMap GoString G} {Ls : GMap GoString WalLay}
    {F F' : GMap Ino SegFl} {dir : GoString} {lay lay' : WalLay} {g0 g : SegG} {γ : G}
    (h : TailsOnly T Ls F) (hT : T !! dir = some γ) (hl : Ls !! dir = some lay)
    (hg0 : lay.segs.getLast? = some g0) (hg : lay'.segs.getLast? = some g)
    (hF : ∀ i, F' !! i ≠ none → i = g.ino ∨ (F !! i ≠ none ∧ i ≠ g0.ino)) :
    TailsOnly T (<[dir := lay']> Ls) F' := by
  intro i hi
  rcases hF i hi with rfl | ⟨hFi, hne⟩
  · exact ⟨dir, γ, lay', g, hT, GMap.lookup_insert _ _ _, hg, rfl⟩
  · obtain ⟨d2, γ2, l2, g2, hT2, hl2, hg2, hi2⟩ := h i hFi
    by_cases hd : d2 = dir
    · subst hd
      rw [hl] at hl2; cases hl2
      rw [hg0] at hg2; cases hg2
      exact absurd hi2.symm hne
    · exact ⟨d2, γ2, l2, g2, hT2, by rw [GMap.lookup_insert_ne _ _ (Ne.symm hd)]; exact hl2, hg2, hi2⟩

/-- **A new WAL's layout** (`Create`'s commit): no tail of it registered. -/
theorem TailsOnly.insert_new {G : Type} {T : GMap GoString G} {Ls : GMap GoString WalLay}
    {F F' : GMap Ino SegFl} {dir : GoString} {lay : WalLay}
    (h : TailsOnly T Ls F) (hLd : Ls !! dir = none) (hF : ∀ i, F' !! i ≠ none → F !! i ≠ none) :
    TailsOnly T (<[dir := lay]> Ls) F' := by
  intro i hi
  obtain ⟨d2, γ2, l2, g2, hT2, hl2, hg2, hi2⟩ := h i (hF i hi)
  have hd : d2 ≠ dir := by rintro rfl; rw [hLd] at hl2; cases hl2
  exact ⟨d2, γ2, l2, g2, hT2, by rw [GMap.lookup_insert_ne _ _ (Ne.symm hd)]; exact hl2, hg2, hi2⟩

/-- **`Create`'s part of the invariant** (W4, framed apart from `WalsOk`): a claim of the area
directory among `cl` holds every WAL name, so that a claim the program holds on a WAL name is known
to be one the invariant has the other half of (`NamesCoh.disj`), whose crashes it reasons about. -/
def WalsCreateOk (jr : Ino) (cl : List Claim) : Prop :=
  ∀ nm, walNameOk nm → ∃ N h, (jr, N, h) ∈ cl ∧ N.Mem nm

/-- A WAL directory's path is not the cleanup's key. -/
theorem child_ne_cleanKey (d b : GoString) : child d b ≠ cleanKey := by
  unfold cleanKey child; simp

/-- The claim `c` occurs once in `cl`. -/
def ClaimOnce (c : Claim) (cl : List Claim) : Prop :=
  ∃ l1 l2, cl = l1 ++ c :: l2 ∧ c ∉ l1 ∧ c ∉ l2

/-- **What the creating map records of the new WAL's directory `J`** (the `walCreating` token's;
for the commit's `DirKeysOk`, W2 log, "the directory-claim map"): `J` is not the area directory, no
claim of `J` among `cl` holds a name but the pipeline's (`walTmps`; the program holds `J`'s claim on
all the others: the shared invariant's `NamesCoh.disj` where the token is made; so `J` is no keyed
WAL's directory, whose claim holds the `.wal` names; and the commit's claim is exclusive on all its
names, `DirClaimExcl`), no other entry's directory is `J`, and the area claim leaves out a `.wal`
name (it is none of a WAL directory's claims, `WalDirClaimOf`; `.only [nm, nm.tmp]`). -/
def CreatingNew (jr : Ino) (cl : List Claim) (CR : GMap GoString (NameSet × NamesH × Ino))
    (dir : GoString) (N : NameSet) (J : Ino) : Prop :=
  J ≠ jr ∧ (∀ c ∈ cl, c.1 = J → ∀ b, b ∉ walTmps → ¬ c.2.1.Mem b) ∧
  (∀ dir' x, dir' ≠ dir → CR !! dir' = some x → x.2.2 ≠ J) ∧
  ∃ b, walNameP b = true ∧ ¬ N.Mem b

/-- **The WALs being created are renamed in claims the invariant holds** (W4, framed): each entry
`dir ↦ (N, h, J)` of the creating map is a claim `(jr, N, h)` of the area directory among `cl`,
coherent, and no other claim of `jr` among `cl` holds one of its names (what the file system's
shared invariant says of claims, `NamesCoh.disj`, recorded where the token is made: the rename's
commit, inside an `os` call's update, cannot open that invariant); the claim occurs once in `cl`
(the commit replaces that one occurrence) and is no other entry's (the commit deletes only its own
entry). A new entry's claim is split off the area claim where its token is made, so it is in no
claim of `cl` before. The cleanup's pin (`cleanKey`, W4 session 4) has all but `CreatingNew`: its claim
is the area claim with the WAL's name merged back, whose directory `J` (recorded as `jr`) is no new
directory. -/
def CreatingOk (jr : Ino) (cl : List Claim) (CR : GMap GoString (NameSet × NamesH × Ino)) : Prop :=
  ∀ dir N h J, CR !! dir = some (N, h, J) → (jr, N, h) ∈ cl ∧ ClaimCoh h jr N ∧
    (∀ c ∈ cl, c ≠ (jr, N, h) → c.1 = jr → ∀ b, N.Mem b → ¬ c.2.1.Mem b) ∧
    ClaimOnce (jr, N, h) cl ∧ (∀ dir' J', dir' ≠ dir → CR !! dir' ≠ some (N, h, J')) ∧
    (dir ≠ cleanKey → CreatingNew jr cl CR dir N J)

/-- **A WAL name of the area with no WAL is absent** (W4, framed; strong absence, against `AbsentOk`'s
"no `.wal` file"): in every claim of the area directory holding it, now, and after every crash the
claims allow. `Create` relies on it twice: `renameWAL`'s `os.RemoveAll(dir)` finds nothing to remove,
and a crash dropping the rename that committed a fresh WAL leaves its name absent (`CrashTo`'s left
disjunct). Established at the start from the boot tree (`WalsStart`: the crash leaves a WAL-less name
absent, `walCrash_pure`). -/
def AbsentNone (s : AbsDiskState) (jr : Ino) (cl : List Claim) (n : Nat) : Prop :=
  ∀ dir nm, InArea s.area dir nm → s.wal !! dir = none →
    (∀ N h, (jr, N, h) ∈ cl → N.Mem nm → h.cur !! nm = none) ∧
    ∀ m', RegionCrashed cl n m' → m'.entry jr nm = none

/-- **A WAL directory's claim, as the invariant has it** (gap C; `DirKeysOk`'s facts of a key): the
directory `j` not the area's, the claim `(j, .except X, hj)` (`X` holding no `.wal` name) once among
the claims, coherent, and no other claim of `j` holding a `.wal` name. -/
def DirClaimOk (jr : Ino) (cl : List Claim) (j : Ino) (X : List GoString) (hj : NamesH) : Prop :=
  j ≠ jr ∧ (∀ b ∈ X, walNameP b = false) ∧ ClaimOnce (j, .except X, hj) cl ∧
    ClaimCoh hj j (.except X) ∧
    ∀ c' ∈ cl, c' ≠ (j, .except X, hj) → c'.1 = j → ∀ b, walNameP b = true → ¬ c'.2.1.Mem b

/-- **A WAL directory's claim is exclusive on all its names** (W7-W12 log, ninth and tenth
sessions; `DirClaimsOk`'s second conjunct): no other claim of `j` among `cl` holds a name of `.except
X`, and `X` is the pipeline's names (`walTmps`: every claim is minted so, `Create`'s and the boot's; unit
`locks`, session 10, for a purge, which removes names of the directory outside `X`), so it holds no
`.wal.broken` name (`DirClaimExcl.not_broken`). `Repair` creates `<seg>.wal.broken` in the claim at an
`os` call's update, where the shared invariant's `NamesCoh.disj` cannot be opened: the name is in the
claim (not in `X`) and in no other claim of `j` (`brokenHist_pure`'s `hothers`). -/
def DirClaimExcl (cl : List Claim) (j : Ino) (X : List GoString) (hj : NamesH) : Prop :=
  X = walTmps ∧
    ∀ c' ∈ cl, c' ≠ (j, .except X, hj) → c'.1 = j → ∀ b, (NameSet.except X).Mem b → ¬ c'.2.1.Mem b

/-- The pipeline's names hold no `.wal.broken` name. -/
theorem walTmps_not_broken : ∀ b ∈ walTmps, ¬ go!".wal.broken" <:+ b := by
  intro b hb
  simp only [walTmps, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> decide

theorem DirClaimExcl.not_broken {cl : List Claim} {j : Ino} {X : List GoString} {hj : NamesH}
    (h : DirClaimExcl cl j X hj) : ∀ b ∈ X, ¬ go!".wal.broken" <:+ b := by
  rw [h.1]; exact walTmps_not_broken

/-- A `.wal` name is none of the pipeline's. -/
theorem not_walTmps_of_wal {b : GoString} (hb : walNameP b = true) : b ∉ walTmps := fun hm => by
  rw [walTmps_not_wal b hm] at hb; cases hb

/-- `DirClaimExcl` of a claim replaced by one of the same directory and names (the claims of `j`
after, but the new one, are claims of `j` before, not the old one). -/
theorem DirClaimExcl.repl {cl cl' : List Claim} {j : Ino} {X : List GoString} {hj hj' : NamesH}
    (h : DirClaimExcl cl j X hj)
    (hsub : ∀ c' ∈ cl', c' ≠ (j, .except X, hj') → c'.1 = j → c' ∈ cl ∧ c' ≠ (j, .except X, hj)) :
    DirClaimExcl cl' j X hj' :=
  ⟨h.1, fun c' hc' hne hcj b hb => h.2 c' (hsub c' hc' hne hcj).1 (hsub c' hc' hne hcj).2 hcj b hb⟩

/-- `DirClaimExcl` under a change of claims adding no claim of `j`. -/
theorem DirClaimExcl.mono {cl cl' : List Claim} {j : Ino} {X : List GoString} {hj : NamesH}
    (h : DirClaimExcl cl j X hj)
    (hsub : ∀ c' ∈ cl', c'.1 = j → c' ≠ (j, .except X, hj) → c' ∈ cl) :
    DirClaimExcl cl' j X hj :=
  h.repl fun c' hc' hne hcj => ⟨hsub c' hc' hcj hne, hne⟩

/-- **Every WAL's directory claim, once and exclusive** (gap C, `DirKeysOk`'s third conjunct): of
every present WAL, keyed or not, so that a holder of its program half can put it back at a later step
(`walParked_putClaim`'s `l1 ++ c :: l2`, no other claim of its key) and the pin can key it
(`walDirKey_insert`); exclusive on all its names (`DirClaimExcl`, for `Repair`'s `.broken` file).
Established at the start (`walInv_alloc`'s `hdirs1`: the boot program's claims), kept by every step
(no claim of a WAL directory changes but a cut's and `Repair`'s create, which keep these facts). -/
def DirClaimsOk (jr : Ino) (Ls : GMap GoString WalLay) (cl : List Claim) : Prop :=
  ∀ dir lay, Ls !! dir = some lay → ∃ X hj, DirClaimOk jr cl lay.j X hj ∧ DirClaimExcl cl lay.j X hj

/-- **The WAL directories' claim keys, and no cut pending** (framed; W2 log, "the directory-claim
map"). Each key `dir ↦ (j, X)` (`walDirKey`, persistent; an open handle holds the program's half of
that claim): the WAL in `dir` has a layout of directory `j`, not the area's; the claim `(j, .except
X, hj)` (`X` holding no `.wal` name) occurs once among the claims, coherent, and no other claim of
`j` holds a `.wal` name (the shared invariant's `NamesCoh.disj`, recorded where the key is made: an
update's opening, inside an `os` call's, cannot open that invariant). And every WAL but the one whose
cut's rename is pending (`c`, `walCutAuth`; the lock token holds `none`) has no alternative layout
(`CrashOkA … none`, i.e. `CrashOk`, of the layout as of the directory's last sync, as `WalFullOk`): a
cut's rename needs it of its WAL. And every WAL's directory claim is once and
exclusive (`DirClaimsOk`, gap C). -/
def DirKeysOk (C : WalCodec) (Mr : WalMarshal) (jr : Ino) (s : AbsDiskState)
    (Ls : GMap GoString WalLay) (cl : List Claim) (n : Nat)
    (K : GMap GoString (Ino × List GoString)) (c : Option GoString) : Prop :=
  (∀ dir j X, K !! dir = some (j, X) → ∃ lay hj, Ls !! dir = some lay ∧ lay.j = j ∧ j ≠ jr ∧
    (∀ b ∈ X, walNameP b = false) ∧ ClaimOnce (j, .except X, hj) cl ∧ ClaimCoh hj j (.except X) ∧
    ∀ c' ∈ cl, c' ≠ (j, .except X, hj) → c'.1 = j → ∀ b, walNameP b = true → ¬ c'.2.1.Mem b) ∧
  (∀ dir d lay, s.wal !! dir = some d → Ls !! dir = some lay → c ≠ some dir →
    CrashOkA C Mr (walFullD d lay.pg lay) (unpurge lay.pg lay) none cl n) ∧
  DirClaimsOk jr Ls cl

theorem walNameP_dotWal : walNameP go!".wal" = true := by decide

theorem exceptMem_dotWal {X : List GoString} (hX : ∀ b ∈ X, walNameP b = false) :
    (NameSet.except X).Mem go!".wal" := fun hb => by
  have h := walNameP_dotWal
  rw [hX _ hb] at h; cases h

/-- The WAL directory's claim is the only claim of `j` on all names but non-`.wal` ones. -/
theorem DirClaimOk.eq_of_mem {jr : Ino} {cl : List Claim} {j : Ino} {X X' : List GoString}
    {hj hj' : NamesH} (h : DirClaimOk jr cl j X hj) (hX' : ∀ b ∈ X', walNameP b = false)
    (hm : (j, NameSet.except X', hj') ∈ cl) : X' = X ∧ hj' = hj := by
  by_cases e : (j, NameSet.except X', hj') = (j, NameSet.except X, hj)
  · simp only [Prod.mk.injEq, NameSet.except.injEq, true_and] at e; exact e
  · exact absurd (exceptMem_dotWal hX') (h.2.2.2.2 _ hm e rfl _ walNameP_dotWal)

/-- **The claim found once by its key** (`walParked_putClaim`'s premises): no other claim of its
directory and names. -/
theorem DirClaimOk.key_once {jr : Ino} {cl : List Claim} {j : Ino} {X : List GoString} {hj : NamesH}
    (h : DirClaimOk jr cl j X hj) : ∃ l1 l2, cl = l1 ++ (j, NameSet.except X, hj) :: l2 ∧
      ∀ c' ∈ l1 ++ l2, (c'.1, c'.2.1) ≠ (j, NameSet.except X) := by
  obtain ⟨-, hX, ⟨l1, l2, hcl, h1, h2⟩, -, hex⟩ := h
  refine ⟨l1, l2, hcl, fun c' hc' e => ?_⟩
  simp only [Prod.mk.injEq] at e
  have hne : c' ≠ (j, NameSet.except X, hj) := by
    rintro rfl
    rcases List.mem_append.1 hc' with h' | h'
    · exact h1 h'
    · exact h2 h'
  have hmem : c' ∈ cl := by rw [hcl]; rcases List.mem_append.1 hc' with h' | h' <;> simp [h']
  refine hex c' hmem hne e.1 _ walNameP_dotWal ?_
  rw [e.2]; exact exceptMem_dotWal hX

/-- `DirClaimsOk` with a layout replaced by one of the same directory. -/
theorem DirClaimsOk.insert {jr : Ino} {Ls : GMap GoString WalLay} {cl : List Claim} {dir : GoString}
    {lay lay' : WalLay} (h : DirClaimsOk jr Ls cl) (hl : Ls !! dir = some lay) (hj : lay'.j = lay.j) :
    DirClaimsOk jr (<[dir := lay']> Ls) cl := by
  intro dir' l hl'
  by_cases e : dir' = dir
  · subst e
    rw [GMap.lookup_insert_eq] at hl'
    cases hl'
    rw [hj]; exact h _ _ hl
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hl'
    exact h _ _ hl'

/-- `DirClaimsOk` under a change of claims keeping each WAL directory's facts. -/
theorem DirClaimsOk.mono_cl {jr : Ino} {Ls : GMap GoString WalLay} {cl cl' : List Claim}
    (h : DirClaimsOk jr Ls cl)
    (hc : ∀ dir lay, Ls !! dir = some lay → ∀ X hj, DirClaimOk jr cl lay.j X hj →
      DirClaimOk jr cl' lay.j X hj)
    (hsub : ∀ dir lay, Ls !! dir = some lay → ∀ X hj, DirClaimOk jr cl lay.j X hj →
      ∀ c' ∈ cl', c'.1 = lay.j → c' ≠ (lay.j, .except X, hj) → c' ∈ cl) :
    DirClaimsOk jr Ls cl' := fun dir lay hl =>
  let ⟨X, hj, hk, hx⟩ := h dir lay hl
  ⟨X, hj, hc dir lay hl X hj hk, hx.mono (hsub dir lay hl X hj hk)⟩

/-- A name of the area a WAL function may change: a WAL name, or `nm.<sfx>` of one (`Create`'s
`nm.tmp`, the cleanup's `nm.broken.<time>`). -/
def AreaSlot (b : GoString) : Prop :=
  ∃ nm, walNameOk nm ∧ (b = nm ∨ ∃ sfx, b = nm ++ go!"." ++ sfx)

/-- **The durable directories resolve through no slot of the area a WAL function changes** (W4,
framed with `AbsentNone`): their lookup in a tree depends on no entry of `jr` at an `AreaSlot` name, so
that `Create`'s rename (of `nm.tmp` onto `nm`) leaves `DirsOk` as it was. -/
def DirsAvoid (R : Roots) (jr : Ino) (s : AbsDiskState) : Prop :=
  ∀ dd, s.dirs !! dd = some () → ∀ m1 m2 : Tree,
    (∀ j b, ¬ (j = jr ∧ AreaSlot b) → m1.entry j b = m2.entry j b) →
    lookupH R (m1, []) dd = lookupH R (m2, []) dd

/-- **Every durable directory is a root** of the shared mode's roots `R` (the boot's, `BootPure.lean`:
the area is durable as a root, and no step adds a durable directory, so the invariant keeps it; the
crash boot reads it off `walInv_crash`). It gives `DirsOk` and `DirsAvoid` (`BootPure.dirsOk_roots`,
`dirsAvoid_roots`). -/
def DirsRoots (R : Roots) (s : AbsDiskState) : Prop :=
  ∀ dd, s.dirs !! dd = some () → ∃ j, (dd, j) ∈ R

/-- `DirsRoots` depends on the durable directories only. -/
theorem DirsRoots.congr {R : Roots} {s s' : AbsDiskState} (h : DirsRoots R s) (e : s'.dirs = s.dirs) :
    DirsRoots R s' := by
  intro dd hd; rw [e] at hd; exact h dd hd

/-- **A WAL directory's segments are at their names** (`ents` its entries): each segment's name
is a `.wal` name, the entry at it the segment's file; every `.wal` entry is a file (W3/W5's gap 1:
`Open` reads the names, `searchIndex` picks a file by them). -/
def SegsNamed (segs : List SegG) (ents : Ents) : Prop :=
  (∀ g ∈ segs, walNameP g.name = true ∧ ents !! g.name = some (.file g.ino)) ∧
  ∀ b e, walNameP b = true → ents !! b = some e → ∃ i, e = .file i

/-- **`SegsNamed` after a crash**: the segments the crash kept named (their files among the
directory's `.wal` files) are at their names; every `.wal` entry is a file, and a segment's (a crash
names no other file at a `.wal` name: `cut`'s rename dropped by a crash leaves its new segment at
no `.wal` name, W2). -/
def SegsNamedC (segs : List SegG) (ents : Ents) : Prop :=
  (∀ g ∈ segs, walNameP g.name = true ∧ (g.ino ∈ walInos ents → ents !! g.name = some (.file g.ino))) ∧
  (∀ b e, walNameP b = true → ents !! b = some e → ∃ i, e = .file i) ∧
  ∀ i ∈ walInos ents, i ∈ segs.map (·.ino)

/-- **Every WAL's segments are at their names** (framed; W3/W5): now, in every claim of its
directory the invariant holds (`WalDirClaim`), and after every crash the claims allow (with the
segments removed since the directory's last sync, which a crash may bring back). Established
at the start (`WalsStart`'s, from the crash: `walCrash_pure`); `cut`'s rename and `Create` must keep
it. And **no claim of a WAL's directory leaves a directory a crash may keep**, but at the pipeline's
names (`HistFoN`, `HistFo.lean`: the crash boot's files-only fact, `walFoRes`; every entry logged in
those claims is a file's or a removal, at an invariant step). -/
def WalsNamed (Ls : GMap GoString WalLay) (cl : List Claim) (n : Nat) : Prop :=
  ∀ dir lay, Ls !! dir = some lay →
    (∀ hj, WalDirClaim lay.j hj cl → SegsNamed lay.segs hj.cur) ∧
    (∀ m', RegionCrashed cl n m' → SegsNamedC (lay.pg ++ lay.segs) (entsOf m' lay.j)) ∧
    ∀ N hj, (lay.j, N, hj) ∈ cl → HistFoN n lay.j N hj

theorem SegsNamed.crash {segs : List SegG} {ents : Ents} (h : SegsNamed segs ents)
    (hsub : ∀ i ∈ walInos ents, i ∈ segs.map (·.ino)) : SegsNamedC segs ents :=
  ⟨fun g hg => ⟨(h.1 g hg).1, fun _ => (h.1 g hg).2⟩, h.2, hsub⟩

/-- `SegsNamed` of a claim's view of the directory, its names all but non-`.wal` ones. -/
theorem SegsNamed.restrict {segs : List SegG} {ents : Ents} {X : List GoString}
    (h : SegsNamed segs ents) (hX : ∀ b ∈ X, walNameP b = false) :
    SegsNamed segs (restrictN (.except X) ents) := by
  have hm : ∀ b, walNameP b = true → (NameSet.except X).Mem b := fun b hb hbX => by
    rw [hX b hbX] at hb; cases hb
  refine ⟨fun g hg => ?_, fun b e hb he => ?_⟩
  · obtain ⟨hw, he⟩ := h.1 g hg
    exact ⟨hw, by rw [restrictN_lookup _ _ _ (hm _ hw)]; exact he⟩
  · rw [restrictN_lookup _ _ _ (hm _ hb)] at he
    exact h.2 b e hb he

/-- The claim `c` is one of a WAL directory's, as `WalDirClaim` has them: on the directory of a
layout of `Ls`, on all names but non-`.wal` ones. -/
def WalDirClaimOf (Ls : GMap GoString WalLay) (c : Claim) : Prop :=
  ∃ dir lay, Ls !! dir = some lay ∧ c.1 = lay.j ∧
    ∃ X : List GoString, c.2.1 = .except X ∧ ∀ b ∈ X, walNameP b = false

noncomputable instance WalDirClaimOf.dec (Ls : GMap GoString WalLay) (c : Claim) :
    Decidable (WalDirClaimOf Ls c) := Classical.propDecidable _

/-- The claim `c` is parked (`walParked`): a WAL directory's, not taken out (its key, the directory's
inode and the claim's names, not in `D`: a step changing the claim's history keeps it out). -/
def ParkedClaim (Ls : GMap GoString WalLay) (D : List (Ino × NameSet)) (c : Claim) : Prop :=
  WalDirClaimOf Ls c ∧ (c.1, c.2.1) ∉ D

noncomputable instance ParkedClaim.dec (Ls : GMap GoString WalLay) (D : List (Ino × NameSet)) (c : Claim) :
    Decidable (ParkedClaim Ls D c) := Classical.propDecidable _

/-- **Every WAL's directory is at its name in the area** (W3/W5's gap 1, framed): in every claim of
the area directory `jr` holding a WAL's name, the entry there is the WAL's directory. `Open` reads
the WAL directory's path through it (from its own half of the area claim, `walAreaRes`). Established
at the start (`WalsStart`), kept by the tail's steps (no claim changes), a cut (the area claims
unchanged, the WAL directory not the area's) and `Create`'s commit (the rename puts the new WAL's
directory at its name; the others' names untouched). And **no WAL's directory is the area
directory** (`lay.j ≠ jr`; W4: `Create`'s merge of its claims back into the area claim after the
commit needs the merged claim to be no WAL directory's, `WalDirClaimOf`; established at the start from
the crash's old invariant, `CrashGood` keeping each layout's directory, kept by every step, which
keeps each layout's directory, and `Create`'s commit, `CreatingNew`'s `J ≠ jr`). **Or nothing** (W4
session 4, `notes/wal-units/create.md`): the cleanup's rename of a WAL being created (`nm` onto
`nm.broken.<time>`) leaves its layout with no entry at its name; that WAL is never registered again (the
pending registration stays its, `walNamesRes`), so a holder of a registered name's claim has the
directory there from `nameShare`, and `Create`'s registration from its own claim. -/
def WalsAt (jr : Ino) (Ls : GMap GoString WalLay) (cl : List Claim) : Prop :=
  ∀ dir lay, Ls !! dir = some lay → lay.j ≠ jr ∧ ∀ N h, (jr, N, h) ∈ cl → N.Mem lay.nm →
    h.cur !! lay.nm = some (.dir lay.j) ∨ h.cur !! lay.nm = none

/-- **`WalsAt` with the directory at every name** (the start's, `walsAt_start`, before any cleanup). -/
def WalsAtS (jr : Ino) (Ls : GMap GoString WalLay) (cl : List Claim) : Prop :=
  ∀ dir lay, Ls !! dir = some lay → lay.j ≠ jr ∧ ∀ N h, (jr, N, h) ∈ cl → N.Mem lay.nm →
    h.cur !! lay.nm = some (.dir lay.j)

theorem WalsAtS.weak {jr : Ino} {Ls : GMap GoString WalLay} {cl : List Claim} (h : WalsAtS jr Ls cl) :
    WalsAt jr Ls cl := fun dir lay hl =>
  ⟨(h dir lay hl).1, fun N hh hm hN => Or.inl ((h dir lay hl).2 N hh hm hN)⟩

/-- No WAL's directory is the area directory (`WalsAt`'s first part). -/
theorem WalsAt.ne {jr : Ino} {Ls : GMap GoString WalLay} {cl : List Claim} (h : WalsAt jr Ls cl)
    {dir : GoString} {lay : WalLay} (hl : Ls !! dir = some lay) : lay.j ≠ jr := (h dir lay hl).1

/-- The area claims at a WAL's name (`WalsAt`'s second part). -/
theorem WalsAt.at {jr : Ino} {Ls : GMap GoString WalLay} {cl : List Claim} (h : WalsAt jr Ls cl)
    {dir : GoString} {lay : WalLay} (hl : Ls !! dir = some lay) {N : NameSet} {hh : NamesH}
    (hm : (jr, N, hh) ∈ cl) (hN : N.Mem lay.nm) :
    hh.cur !! lay.nm = some (.dir lay.j) ∨ hh.cur !! lay.nm = none :=
  (h dir lay hl).2 N hh hm hN

/-- `WalsAt.at` where the claim holds a directory at the name. -/
theorem WalsAt.at_dir {jr : Ino} {Ls : GMap GoString WalLay} {cl : List Claim} (h : WalsAt jr Ls cl)
    {dir : GoString} {lay : WalLay} (hl : Ls !! dir = some lay) {N : NameSet} {hh : NamesH}
    (hm : (jr, N, hh) ∈ cl) (hN : N.Mem lay.nm) {J : Ino} (hJ : hh.cur !! lay.nm = some (.dir J)) :
    hh.cur !! lay.nm = some (.dir lay.j) := by
  rcases h.at hl hm hN with e | e
  · exact e
  · rw [hJ] at e; cases e

/-- A claim of the area directory is no WAL directory's claim (`WalsAt`'s first part). -/
theorem WalsAt.not_walDirClaimOf {jr : Ino} {Ls : GMap GoString WalLay} {cl : List Claim}
    (h : WalsAt jr Ls cl) (c : Claim) (hc : c.1 = jr) : ¬ WalDirClaimOf Ls c := by
  rintro ⟨dir, lay, hl, hj, -⟩
  exact h.ne hl (hj ▸ hc)

/-- **`WalsAt` under a change of layouts and claims**: every new layout one of a key with the same
name and directory before, every new claim of the area one before. -/
theorem walsAt_congr {jr : Ino} {Ls Ls' : GMap GoString WalLay} {cl cl' : List Claim}
    (hL : ∀ dir lay', Ls' !! dir = some lay' →
      ∃ lay, Ls !! dir = some lay ∧ lay.nm = lay'.nm ∧ lay.j = lay'.j)
    (hc : ∀ N h, (jr, N, h) ∈ cl' → (jr, N, h) ∈ cl) (h : WalsAt jr Ls cl) : WalsAt jr Ls' cl' := by
  intro dir lay' hl'
  obtain ⟨lay, hl, hnm, hj⟩ := hL dir lay' hl'
  refine ⟨hj ▸ h.ne hl, fun N hh hm hN => ?_⟩
  rw [← hnm, ← hj]
  exact h.at hl (hc N hh hm) (hnm ▸ hN)

/-- The layout at a key replaced by one of the same name and directory (the tail's steps, a cut). -/
theorem walsAt_insert {jr : Ino} {Ls : GMap GoString WalLay} {cl : List Claim} {dir : GoString}
    {lay lay' : WalLay} (hl : Ls !! dir = some lay) (hnm : lay'.nm = lay.nm) (hj : lay'.j = lay.j)
    (h : WalsAt jr Ls cl) : WalsAt jr (<[dir := lay']> Ls) cl := by
  refine walsAt_congr (fun dir' l hl' => ?_) (fun _ _ hm => hm) h
  by_cases hd : dir' = dir
  · subst hd
    rw [GMap.lookup_insert_eq] at hl'
    cases hl'
    exact ⟨lay, hl, hnm.symm, hj.symm⟩
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm hd)] at hl'
    exact ⟨l, hl', rfl, rfl⟩

/-- A claim of another directory than the area's replaced (a cut's sync logs the WAL directory's). -/
theorem walsAt_mid {jr : Ino} {Ls : GMap GoString WalLay} {l1 l2 : List Claim} {c c' : Claim}
    (hne : c'.1 ≠ jr) (h : WalsAt jr Ls (l1 ++ c :: l2)) : WalsAt jr Ls (l1 ++ c' :: l2) := by
  refine walsAt_congr (fun dir l hl => ⟨l, hl, rfl, rfl⟩) (fun N hh hm => ?_) h
  simp only [List.mem_append, List.mem_cons] at hm ⊢
  rcases hm with hm | hm | hm
  · exact Or.inl hm
  · exact absurd (by rw [← hm]) hne
  · exact Or.inr (Or.inr hm)

/-- **Every WAL's metadata is shorter than `2^41` and not empty, and no index of its history is
`2^64 - 1`** (a framed conjunct of `walInvBody`; the plan's W1 log, fifteenth session; W3/W5 log,
twenty-seventh session, ledger 2026-11-14): `Create` takes the metadata's bounds (its spec's premises:
not empty, so that a handle's metadata slice is non-nil, `cut`'s record encoding it present) and
starts the history empty, `walInv_alloc` takes all three of the WALs found at boot, `Save` and
`SaveSnapshot` append operations of indices below `2^64 - 1` (their premises, `walInvBody_append`'s
`hox`), and no other step changes a WAL's metadata or history. `ReadAll` reads it (`walInv_readGive`):
the metadata record it decodes and returns, and the indices `w.enti`/`w.snapi` it reads, whose maximum
plus one `cut` names its next segment with. -/
def WalsBounded (s : AbsDiskState) : Prop :=
  ∀ dir d, s.wal !! dir = some d →
    d.metadata.length < 2 ^ 41 ∧ d.metadata ≠ [] ∧ ¬ walHasMaxIdx (histM d)

/-- A history appended with operations of no maximal index has none if it had none. -/
theorem walHasMaxIdx_append {H H' : WalHist} (h : ¬ walHasMaxIdx H) (h' : ¬ walHasMaxIdx H') :
    ¬ walHasMaxIdx (H ++ H') := by
  rintro ⟨o, ho, hm⟩
  rcases List.mem_append.1 ho with ho | ho
  · exact h ⟨o, ho, hm⟩
  · exact h' ⟨o, ho, hm⟩

/-- `WalsBounded` is kept by a change of WAL states keeping each present WAL's metadata and history. -/
theorem WalsBounded.mono {s s' : AbsDiskState} (h : WalsBounded s)
    (h' : ∀ dir d', s'.wal !! dir = some d' →
      ∃ d, s.wal !! dir = some d ∧ d'.metadata = d.metadata ∧ d'.H = d.H) :
    WalsBounded s' := by
  intro dir d' hd'
  obtain ⟨d, hd, he, hH⟩ := h' dir d' hd'
  have hhm : histM d' = histM d := by unfold histM; rw [hH]
  rw [he, hhm]; exact h dir d hd

/-- `WalsBounded` with one WAL's state set to a bounded one. -/
theorem walsBounded_ins {s s' : AbsDiskState} {dir : GoString} {d' : WalDur} (h : WalsBounded s)
    (hw : s'.wal = <[dir := d']> s.wal)
    (hd' : d'.metadata.length < 2 ^ 41 ∧ d'.metadata ≠ [] ∧ ¬ walHasMaxIdx (histM d')) :
    WalsBounded s' := by
  intro k e he
  rw [hw] at he
  by_cases hk : k = dir
  · subst hk; rw [GMap.lookup_insert_eq] at he; cases he; exact hd'
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm hk)] at he; exact h k e he

/-- `WalsBounded` with one WAL's state set to one with the same metadata and history. -/
theorem walsBounded_insSame {s s' : AbsDiskState} {dir : GoString} {d d' : WalDur} (h : WalsBounded s)
    (hw : s'.wal = <[dir := d']> s.wal) (hd : s.wal !! dir = some d) (hm : d'.metadata = d.metadata)
    (hH : d'.H = d.H) : WalsBounded s' :=
  walsBounded_ins h hw (by
    have hhm : histM d' = histM d := by unfold histM; rw [hH]
    rw [hm, hhm]; exact h dir d hd)

/-- `WalsBounded` with one WAL's history appended with an operation of no maximal index. -/
theorem walsBounded_app {s s' : AbsDiskState} {dir : GoString} {d d' : WalDur} (h : WalsBounded s)
    (hw : s'.wal = <[dir := d']> s.wal) (hd : s.wal !! dir = some d) (hm : d'.metadata = d.metadata)
    {o : WalOpG WalEnt} (hH : d'.H = d.H ++ [o]) (ho : ¬ walHasMaxIdx [o.toM]) : WalsBounded s' :=
  walsBounded_ins h hw (by
    obtain ⟨h1, h2, h3⟩ := h dir d hd
    have hhm : histM d' = histM d ++ [wop d.H o] := by unfold histM; rw [hH, histN_snoc']
    rw [hm, hhm]; exact ⟨h1, h2, walHasMaxIdx_append h3 (fun h => ho ((walHasMaxIdx_wop d.H o).1 h))⟩)

/-- `WalsBounded` across an update of one WAL keeping its metadata and history (`absDiskUpd`). -/
theorem walsBounded_upd {s : AbsDiskState} {dir : GoString} {f : WalDur → WalDur} (h : WalsBounded s)
    (hm : ∀ d, (f d).metadata = d.metadata) (hH : ∀ d, (f d).H = d.H) :
    WalsBounded (absDiskUpd s dir f) := by
  unfold absDiskUpd
  cases hd : s.wal !! dir with
  | none => exact h
  | some d => exact walsBounded_insSame h rfl hd (hm d) (hH d)

/-- `DirsRoots` across an update of one WAL (`absDiskUpd`: the durable directories kept). -/
theorem DirsRoots.upd {R : Roots} {s : AbsDiskState} {dir : GoString} {f : WalDur → WalDur}
    (h : DirsRoots R s) : DirsRoots R (absDiskUpd s dir f) := by
  unfold absDiskUpd
  cases s.wal !! dir with
  | none => exact h
  | some d => exact h

/-- **The last segment synced** (`TailIdle`'s third part; the W7-W12 log, sixth session): every byte of
the last segment durable, and zeros known (`OsMeta.zf`) only from its end on. Then an fdatasync of an
idle tail (`Close` of a handle that never registered it: `WAL.Close.spec` (state `opening`)) changes nothing the
invariant says but the segment's `OsMeta` (`OsMeta.synced`, `walInvBody_syncIdle`). Established by a
crash (the segments are their files' images, `initMeta`: zeros known from the last page's end), by
`Create`'s commit (its segment fsynced before the rename) and by `Close`'s unregistration (after its
`sync`: `TailMetaS`, `CloseHandle.lean`). -/
def TailSynced (lay : WalLay) : Prop :=
  ∀ g, lay.segs.getLast? = some g → (∀ y ∈ g.bs, y = durB y.1) ∧ ∀ z, g.om.zf = some z → g.bs.length ≤ z

/-- **The last segment unmapped** (`TailIdle`'s fifth part; W1 log, twenty-eighth session, finding C):
no WAL segment is ever mapped (a crash's `initMeta` has no mapping, `Create`'s and `Close`'s handles have
`TailMeta`'s `maps = ∅`, a sync keeps the mappings), which `ZeroToEnd`'s truncate and `fallocate` need
of the tail `ReadAll` registers (`TailMetaR`). -/
def TailMaps (lay : WalLay) : Prop := ∀ g, lay.segs.getLast? = some g → g.om.maps = ∅

/-- **A WAL's tail idle** (`WalTailIdle`'s, W3/W5 fifteenth session): no resize window open on its last
segment (`TailExact`), its last segment's stream all written (`wr` its length) and synced (`TailSynced`,
and `so = wr`), its last segment unmapped (`TailMaps`). What `ReadAll` needs
of a WAL no handle has registered: without it, it could succeed with the history's last records missing
(the reader stops at the zeros past `wr`); `so = wr` gives the record boundary its registration needs
(`TailIdle.bound`; W1 log, twenty-eighth session, finding D). -/
def TailIdle (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  TailExact lay ∧ lay.wr = (segStream C Mr d lay.cuts lay.cuts.length).length ∧ TailSynced lay ∧
    lay.so = lay.wr ∧ TailMaps lay

theorem TailIdle.synced {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    (h : TailIdle C Mr d lay) : TailSynced lay := h.2.2.1

theorem TailIdle.so {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    (h : TailIdle C Mr d lay) : lay.so = lay.wr := h.2.2.2.1

theorem TailIdle.maps {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay}
    (h : TailIdle C Mr d lay) : TailMaps lay := h.2.2.2.2

/-- **An exact last segment all durable is synced to its write position** (`TailLast`'s `ByteOk`: a
written byte not synced has a second candidate, which `durB` has not): what `Close` and `Create`'s
commit give `TailIdle`'s `so = wr` from. -/
theorem TailLast.so_eq {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {g : SegG}
    (h : TailLast C Mr d lay g) (hdur : ∀ y ∈ g.bs, y = durB y.1) : lay.so = lay.wr := by
  obtain ⟨h1, -, h3, h4, h5, -⟩ := h
  refine Nat.le_antisymm h1 (Nat.le_of_not_lt fun hlt => ?_)
  have hb : lay.so < g.bs.length := by omega
  have hok := h5 lay.so g.bs[lay.so] (List.getElem?_eq_getElem hb)
  have hd := hdur _ (List.getElem_mem hb)
  have hw : decide (lay.so < lay.wr) = true := by simp; omega
  have hs : decide (lay.so < lay.so) = false := by simp
  rw [hw, hs] at hok
  obtain ⟨ex, he, -, -, hif⟩ := hok
  simp only [if_true] at hif
  rw [hd] at he
  simp only [durB, List.cons.injEq] at he
  exact hif.2 he.2.symm
/-- `TailIdle` depends on the WAL's history and metadata only. -/
theorem TailIdle.congr {C : WalCodec} {Mr : WalMarshal} {d d' : WalDur} {lay : WalLay}
    (h : TailIdle C Mr d lay) (hH : d'.H = d.H) (hmd : d'.metadata = d.metadata) :
    TailIdle C Mr d' lay := by
  have e : segRecs C Mr d' lay.cuts = segRecs C Mr d lay.cuts := by
    simp [segRecs, histM, hH, hmd]
  refine ⟨h.1, ?_, h.2.2⟩
  unfold segStream; rw [e]; exact h.2.1

/-- **An idle tail's record boundary** (finding D): synced to its write position, which is its stream's
end, so the boundary is all its records (`z0 ≤ wr` from `TailLast`). -/
theorem TailIdle.bound {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (habs : WalAbsD C Mr d lay ents) (h : TailIdle C Mr d lay) : TailBound C Mr d lay := by
  obtain ⟨g, hg⟩ : ∃ g, lay.segs.getLast? = some g := by
    cases e : lay.segs.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 e) habs.nonempty
    | some g => exact ⟨g, rfl⟩
  have hl := (habs.last g hg).1 (h.1 g hg)
  have hz0 : lay.z0 ≤ lay.wr := hl.2.2.2.2.2.1
  refine ⟨((segRecs C Mr d lay.cuts).getD lay.cuts.length []).length, Nat.le_refl _, ?_⟩
  rw [List.take_length, h.so, Nat.max_eq_left hz0, h.2.1]
  rfl

/-- **Every WAL no handle has registered is idle** (`walTailsRes`'s third part; W3/W5 fifteenth session,
the coordinator's `WalTailIdle`): established by a crash (`CrashStart`: `wr = so = z0 = |stream|`), by
`Create`'s commit, and by a handle's unregistration (`Close`, W10's obligation); kept by every step (the
steps that change a WAL's layout or history are on registered WALs). -/
def WalTailIdle {G : Type} (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (T : GMap GoString G) : Prop :=
  ∀ dir d lay, T !! dir = none → s.wal !! dir = some d → Ls !! dir = some lay → TailIdle C Mr d lay

/-- **`WalTailIdle` as a registered WAL changes** (its tail's steps, its appends, its cut): nothing
changes elsewhere. -/
theorem WalTailIdle.of_reg {G : Type} {C : WalCodec} {Mr : WalMarshal} {s s' : AbsDiskState}
    {Ls Ls' : GMap GoString WalLay} {T : GMap GoString G} (dir : GoString) (hT : T !! dir ≠ none)
    (hs : ∀ k, k ≠ dir → s'.wal !! k = s.wal !! k) (hL : ∀ k, k ≠ dir → Ls' !! k = Ls !! k)
    (h : WalTailIdle C Mr s Ls T) : WalTailIdle C Mr s' Ls' T := by
  intro k d lay hk hd hl
  have hkd : k ≠ dir := by rintro rfl; exact hT hk
  rw [hs k hkd] at hd; rw [hL k hkd] at hl
  exact h k d lay hk hd hl

/-- **`WalTailIdle` as the WALs' states change but not their histories and metadata.** -/
theorem WalTailIdle.mono {G : Type} {C : WalCodec} {Mr : WalMarshal} {s s' : AbsDiskState}
    {Ls : GMap GoString WalLay} {T : GMap GoString G}
    (hs : ∀ dir d', s'.wal !! dir = some d' →
      ∃ d, s.wal !! dir = some d ∧ d'.H = d.H ∧ d'.metadata = d.metadata)
    (h : WalTailIdle C Mr s Ls T) : WalTailIdle C Mr s' Ls T := by
  intro k d' lay hk hd hl
  obtain ⟨d, hd0, hH, hmd⟩ := hs k d' hd
  exact (h k d lay hk hd0 hl).congr hH hmd

end pure

section inv
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
  [W : WalGS GF]

instance walOsBytes_timeless (i : Ino) (off : Nat) (dq : DFrac) (xs : List ByteG) :
    Timeless (osBytes (L := L) i off dq xs) := by unfold osBytes; infer_instance

/-- The invariant's halves of a named segment: of its `OsMeta` and of all its bytes. -/
def segRes (g : SegG) : IProp GF :=
  iprop(osMeta (L := L) g.ino (DFrac.own (1 : Qp).half) g.om ∗
    osBytes (L := L) g.ino 0 (DFrac.own (1 : Qp).half) g.bs)

/-- The invariant's halves of every named segment of every WAL. -/
def laysRes (Ls : GMap GoString WalLay) : IProp GF :=
  iprop([∗map] _dir ↦ lay ∈ Ls, [∗list] g ∈ lay.pg ++ lay.segs, segRes (L := L) g)

theorem laysRes_list (Ls : GMap GoString WalLay) :
    laysRes (L := L) Ls ⊣⊢ [∗list] g ∈ segsAll Ls, segRes (L := L) g := by
  unfold laysRes segsAll
  rw [BigSepL.bigSepL_flatMap]
  exact BigSepM.bigSepM_toList

/-- **The invariant's part of a segment, a change maybe in flight on it** (`F` by inode): idle, its
halves (`segRes`); with a write in flight, the write's token and the halves of the bytes around it,
the layout holding the segment as the write announced it (`SegFl.Ok`); with a resize in flight
(I3b), its token (`rsTok`, holding the bytes it cuts off) and the halves of the bytes below, the
layout holding the segment as the resize announced it (`SegFl.OkR`). -/
def segResF (F : GMap Ino SegFl) (g : SegG) : IProp GF :=
  match F !! g.ino with
  | none => segRes (L := L) g
  | some fl => match fl.rz with
    | none => iprop(pwTok (L := L) fl.t g.ino fl.off fl.data fl.m
          (cfRange fl.m fl.bs fl.off fl.data.length) fl.n ∗
        osBytes (L := L) g.ino 0 (DFrac.own (1 : Qp).half) (fl.bs.take (cfLo fl.m fl.off)) ∗
        osBytes (L := L) g.ino (cfHi fl.m fl.off fl.data.length) (DFrac.own (1 : Qp).half)
          (fl.bs.drop (cfHi fl.m fl.off fl.data.length)) ∗ ⌜fl.Ok g⌝)
    | some (tr, tg) => iprop(rsTok (L := L) tr fl.t g.ino tg fl.m (fl.bs.drop (min fl.m.size tg)) fl.n ∗
        osBytes (L := L) g.ino 0 (DFrac.own (1 : Qp).half) (fl.bs.take (min fl.m.size tg)) ∗
        ⌜fl.OkR tr tg g⌝)

/-- The invariant's parts of every named segment of every WAL, the writes in flight `F`. -/
def laysResF (F : GMap Ino SegFl) (Ls : GMap GoString WalLay) : IProp GF :=
  iprop([∗list] g ∈ segsAll Ls, segResF (L := L) F g)

theorem laysResF_empty (Ls : GMap GoString WalLay) :
    laysResF (L := L) ∅ Ls ⊣⊢ laysRes (L := L) Ls := by
  refine BiEntails.trans ?_ (laysRes_list (L := L) Ls).symm
  unfold laysResF segResF
  have h : ∀ i : Ino, (∅ : GMap Ino SegFl) !! i = none := fun i => by simp
  simp only [h]
  exact .rfl

instance segResF_timeless (F : GMap Ino SegFl) (g : SegG) : Timeless (segResF (L := L) F g) := by
  unfold segResF segRes pwTok rsTok osTok osMeta
  split
  · infer_instance
  · split <;> infer_instance

/-- **A lent tail** (I3b, `wal-tc14`, option (d) of the `wal-tc13` entry): a registered directory
(`T`) whose tail record is `γ`, of a layout whose `old` is `k` long (`x = (γ, k, p)`, `p` the kind:
`true` registered, not yet zeroed, then with F-Z or `RepOld`: the W7-W12 log, thirteenth session,
option (A) of the twelfth's). -/
def LentOk (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (x : LentE) : Prop :=
  T !! dir = some x.1 ∧ ∃ lay, Ls !! dir = some lay ∧ lay.old.length = x.2.1 ∧
    (x.2.2.1 = true → TailZeros lay ∨ RepOld lay)

/-- (TORN, `notes/torn-wal.md`) **A lent entry's target is its layout's** (`WalLay.tgt`): the handle's
reader-stop facts name it (`walLentTokT`, `TailMetaE`), and the fdatasync reads the layout's target off it. -/
def LentTgt (Ls : GMap GoString WalLay) (dir : GoString) (t : List WalEnc.WalRec) : Prop :=
  ∀ lay, Ls !! dir = some lay → lay.tgt = t

/-- **A lent entry's facts** (`walLentRes`): `LentOk`, and its target its layout's (`LentTgt`). -/
def LentOkT (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString) (x : LentE) : Prop :=
  LentOk T Ls dir x ∧ LentTgt Ls dir x.2.2.2.2

/-- `LentTgt` off the directory a step changes. -/
theorem LentTgt.insert_ne {Ls : GMap GoString WalLay} {dir d : GoString} {lay' : WalLay} {t : List WalEnc.WalRec}
    (e : d ≠ dir) (h : LentTgt Ls d t) : LentTgt (<[dir := lay']> Ls) d t := by
  intro la hla; rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla; exact h la hla

/-- `LentTgt` at the directory a step changes, its target kept. -/
theorem LentTgt.insert_eq {Ls : GMap GoString WalLay} {dir : GoString} {lay lay' : WalLay} {t : List WalEnc.WalRec}
    (hl : Ls !! dir = some lay) (ht : lay'.tgt = lay.tgt) (h : LentTgt Ls dir t) :
    LentTgt (<[dir := lay']> Ls) dir t := by
  intro la hla; rw [GMap.lookup_insert] at hla; cases hla; rw [ht]; exact h lay hl

/-- A lent entry of kind `false` (`walLentRes_lend`, `walLentRes_pendStop`). -/
theorem LentOk.kindFalse {T : GMap GoString GName} {Ls : GMap GoString WalLay} {dir : GoString}
    {γ : GName} {k : Nat} {p b : Bool} {t : List WalEnc.WalRec} (h : LentOk T Ls dir (γ, k, p, b, t)) :
    LentOk T Ls dir (γ, k, false, b, t) := by
  obtain ⟨hT, la, hla, hlen, -⟩ := h
  exact ⟨hT, la, hla, hlen, fun h => by cases h⟩

/-- `LentOk` does not read the torn bit. -/
theorem LentOk.bit {T : GMap GoString GName} {Ls : GMap GoString WalLay} {dir : GoString}
    {γ : GName} {k : Nat} {p b b' : Bool} {t t' : List WalEnc.WalRec} (h : LentOk T Ls dir (γ, k, p, b, t)) :
    LentOk T Ls dir (γ, k, p, b', t') := h

/-- **No tail of `dir` registered, not yet zeroed** (`M`, the lent tails). -/
def NotPend (M : GMap GoString (LentE)) (dir : GoString) : Prop :=
  ∀ x, M !! dir = some x → x.2.2.1 = false

/-- **F-Z of every registered tail but those registered, not yet zeroed** (I3b, `wal-tc15`); a lent
one (kind `false`) may instead have `TailPend` (a pending tail whose reader stopped at `wr`,
`walLentRes_pendStop`; `wal-tc17`, finding B). -/
def ZerosOk (T : GMap GoString GName) (Ls : GMap GoString WalLay) (M : GMap GoString (LentE)) :
    Prop :=
  ∀ dir lay, T !! dir ≠ none → Ls !! dir = some lay → NotPend M dir →
    TailZeros lay ∨ (M !! dir ≠ none ∧ TailPend lay)

/-- A registered tail not lent has F-Z. -/
theorem ZerosOk.zeros {T : GMap GoString GName} {Ls : GMap GoString WalLay}
    {M : GMap GoString (LentE)} (h : ZerosOk T Ls M) {dir : GoString} {lay : WalLay}
    (hT : T !! dir ≠ none) (hl : Ls !! dir = some lay) (hM : M !! dir = none) : TailZeros lay :=
  (h dir lay hT hl (fun x hx => by rw [hM] at hx; cases hx)).elim id (fun h => absurd hM h.1)

/-- **Every unregistered WAL's tail: F-Z, or nothing written past the start's frames** (I3b,
`wal-tc15`): a crash leaves `wr = z0`; `Create`'s, `Close`'s (the key's holder's) tails have F-Z; an idle
tail's fdatasync keeps both. What `ReadAll`'s registration (`walTailsRes_registerPend`) reads. -/
def IdleZ0 (T : GMap GoString GName) (Ls : GMap GoString WalLay) : Prop :=
  ∀ dir lay, T !! dir = none → Ls !! dir = some lay → TailZ0 lay

theorem IdleZ0.insert {T : GMap GoString GName} {Ls : GMap GoString WalLay} {dir : GoString} {lay' : WalLay}
    (h : IdleZ0 T Ls) (hz : TailZ0 lay') : IdleZ0 T (<[dir := lay']> Ls) := by
  intro d la hT hla
  by_cases e : d = dir
  · subst e; rw [GMap.lookup_insert] at hla; cases hla; exact hz
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla; exact h d la hT hla

theorem IdleZ0.reg {T : GMap GoString GName} {Ls : GMap GoString WalLay} {dir : GoString} {γ : GName}
    (h : IdleZ0 T Ls) : IdleZ0 (<[dir := γ]> T) Ls := by
  intro d la hT hla
  by_cases e : d = dir
  · subst e; rw [GMap.lookup_insert] at hT; cases hT
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hT; exact h d la hT hla

/-- **A directory whose incarnation is torn has no tail registered, or only `ReadAll`'s pending one** (W1
Type bytes, `notes/axiom-review/w1-typebytes-design.md` §9.2): `T` the registered tails (`walTailsRes`), `M`
the lent ones with their kind (`walLentRes`), `Tc` the torn directories (`walTornAuth`). -/
def TornReg (T : GMap GoString GName) (M : GMap GoString (LentE)) (Tc : GSet GoString) :
    Prop :=
  ∀ dir, (dir ∈ Tc → T !! dir = none ∨ ∃ γ k t, M !! dir = some (γ, k, true, true, t)) ∧
    (∀ γ k t, M !! dir = some (γ, k, true, true, t) → dir ∈ Tc)

theorem TornReg.upd {T T' : GMap GoString GName} {M M' : GMap GoString (LentE)}
    {Tc : GSet GoString} (dir : GoString) (h : TornReg T M Tc)
    (hT : ∀ d, d ≠ dir → T' !! d = T !! d) (hM : ∀ d, d ≠ dir → M' !! d = M !! d)
    (hdir : ((dir ∈ Tc → T !! dir = none ∨ ∃ γ k t, M !! dir = some (γ, k, true, true, t)) ∧
        (∀ γ k t, M !! dir = some (γ, k, true, true, t) → dir ∈ Tc)) →
      (dir ∈ Tc → T' !! dir = none ∨ ∃ γ k t, M' !! dir = some (γ, k, true, true, t)) ∧
        (∀ γ k t, M' !! dir = some (γ, k, true, true, t) → dir ∈ Tc)) : TornReg T' M' Tc := by
  intro d
  by_cases e : d = dir
  · subst e; exact hdir (h d)
  · rw [hT d e, hM d e]; exact h d

theorem tornReg_empty (T : GMap GoString GName) : TornReg T (∅ : GMap GoString (LentE)) ∅ :=
  fun d => ⟨fun h => absurd h (GMap.not_elem_of_empty d), fun γ k t h => by
    rw [GMap.lookup_empty] at h; cases h⟩

/-- **Every torn directory's WAL meets a torn type** (W1 Type bytes, design §2.3, §9.3): its tail is
`TailTorn`. Not in the invariant yet (stage 3, with the first insertion into `Tc`). -/
def TornOk (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (Tc : GSet GoString) : Prop :=
  ∀ dir ∈ Tc, ∃ d lay, s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ TailTorn C Mr d lay

variable {tt : TornTag → GoString → Prop}

omit [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext] in
theorem TailTorn.congr {C : WalCodec} {Mr : WalMarshal} {d d' : WalDur} {lay : WalLay}
    (hH : d'.H = d.H) (hmd : d'.metadata = d.metadata) (h : TailTorn C Mr d lay) :
    TailTorn C Mr d' lay := by
  have e : segStream C Mr d' lay.cuts lay.cuts.length = segStream C Mr d lay.cuts lay.cuts.length := by
    simp [segStream, segRecs, histM, hH, hmd]
  have e' : recsOfSegs C Mr d'.metadata (segsOf (histM d') lay.cuts) =
      recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts) := by
    simp [histM, hH, hmd]
  unfold TailTorn; rw [e, e']; exact h

omit [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext] in
/-- `TailTorn` reads only the layout's `z0`, `cuts` and `old`. -/
theorem TailTorn.congr_lay {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay lay' : WalLay}
    (hz : lay'.z0 = lay.z0) (hc : lay'.cuts = lay.cuts) (ho : lay'.old = lay.old) (h : TailTorn C Mr d lay) :
    TailTorn C Mr d lay' := by
  unfold TailTorn; rw [hz, hc, ho]; exact h

/-- **The tail's handle is torn** ((T) of `notes/axiom-review/w1-typebytes-design.md` §29.1.3, §30.1, kept by
(B') §31.2): the last segment's bytes, read from `z0` at the chain's CRC, meet a `Type`-0 record. At an exact tail
they are `old` (so this is `TailTorn`'s second conjunct); `Repair`'s truncate keeps it by its bit (`repTie`), and
the window's fdatasync (`syncLayP`) needs it to keep `TailTorn`. Read below the segment's least crash size `lo`
(T3 non-return, WAL lead 47's ledger entry): what a crash keeps of the handle, in an exact tail and in a resize window
alike (`crash_tail_tornH`); a resize's announce lowers `lo` to `min lo tg`, where its own fact holds. -/
def TornHandle (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  ∀ g, lay.segs.getLast? = some g →
    TornAt C ((g.bs.take g.om.lo).map (·.1)) lay.z0
      (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))

omit [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext] in
/-- **A tear below `t` is a tear below every `t' ≥ t`.** -/
theorem TornAt.take_mono {C : WalCodec} {img : List w8} {off : Nat} {c : w32} {t t' : Nat} (ht : t ≤ t')
    (h : TornAt C (img.take t) off c) : TornAt C (img.take t') off c := by
  apply TornAt.of_take (t := t)
  rw [List.take_take, Nat.min_eq_left ht]; exact h

omit [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext] in
/-- **The handle's whole bytes are torn** (`TornHandle`'s form before it read below `lo` only). -/
theorem TornHandle.full {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} (h : TornHandle C Mr d lay) :
    ∀ g, lay.segs.getLast? = some g →
      TornAt C (g.bs.map (·.1)) lay.z0 (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts))) :=
  fun g hg => TornAt.of_take (t := g.om.lo) (by rw [← List.map_take]; exact h g hg)

omit [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext] in
theorem TornHandle.congr {C : WalCodec} {Mr : WalMarshal} {d d' : WalDur} {lay : WalLay}
    (hH : d'.H = d.H) (hmd : d'.metadata = d.metadata) (h : TornHandle C Mr d lay) :
    TornHandle C Mr d' lay := by
  have e' : recsOfSegs C Mr d'.metadata (segsOf (histM d') lay.cuts) =
      recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts) := by
    simp [histM, hH, hmd]
  unfold TornHandle; rw [e']; exact h

omit [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [GoGlobalContext] in
/-- `TornHandle` reads only the layout's `z0`, `cuts` and last segment. -/
theorem TornHandle.congr_lay {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay lay' : WalLay}
    (hz : lay'.z0 = lay.z0) (hc : lay'.cuts = lay.cuts) (hg : lay'.segs.getLast? = lay.segs.getLast?)
    (h : TornHandle C Mr d lay) : TornHandle C Mr d lay' := by
  intro g hg'; rw [hz, hc]; exact h g (hg ▸ hg')

/-- **An idle torn tail's handle is torn** (§31.2 item 7, the exact tail of §29.1.2): its last segment's values
from `wr = z0` on are `old`'s (`tornAt_of_tailLast`). -/
theorem tornHandle_of_idle {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (habs : WalAbsD C Mr d lay ents) (hi : TailIdle C Mr d lay) (ht : TailTorn C Mr d lay) :
    TornHandle C Mr d lay := by
  intro g hg
  have h := tornAt_of_tailLast (habs.lastEx hi.1 g hg) hi.2.1 ht
  rw [(hi.1 g hg).1, List.take_length, ht.1, ← hi.2.1]; exact h

/-- **The directories whose layout is torn** (W1 Type bytes, design §15.3): `TornOk`'s predicate, the `tt`
`walTailsRes` passes to `walLentRes`. -/
def tornIn (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay) (dir : GoString) :
    Prop :=
  ∃ d lay, s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ TailTorn C Mr d lay ∧ TornHandle C Mr d lay

/-- `tornIn` off the directories a step changes. -/
theorem tornIn_of_eq {C : WalCodec} {Mr : WalMarshal} {s s' : AbsDiskState} {Ls Ls' : GMap GoString WalLay}
    {d : GoString} (hs : s'.wal !! d = s.wal !! d) (hL : Ls' !! d = Ls !! d) (h : tornIn C Mr s Ls d) :
    tornIn C Mr s' Ls' d := by
  obtain ⟨x, lay, h1, h2, h3, h4⟩ := h; exact ⟨x, lay, hs ▸ h1, hL ▸ h2, h3, h4⟩

/-- `tornIn` off the one directory a step changes (the `h` of `walLentRes_tt_key`/`_tt_lent`). -/
theorem tornIn_ne {C : WalCodec} {Mr : WalMarshal} {s s' : AbsDiskState} {Ls Ls' : GMap GoString WalLay}
    {dir : GoString} (hs : ∀ d, d ≠ dir → s'.wal !! d = s.wal !! d) (hL : ∀ d, d ≠ dir → Ls' !! d = Ls !! d) :
    ∀ d, d ≠ dir → tornIn C Mr s Ls d → tornIn C Mr s' Ls' d :=
  fun d e h => tornIn_of_eq (hs d e) (hL d e) h

/-- `tornIn` across a step that changes only `dir`, where `dir` was not torn. -/
theorem tornIn_ne' {C : WalCodec} {Mr : WalMarshal} {s s' : AbsDiskState} {Ls Ls' : GMap GoString WalLay}
    {dir : GoString} (hs : ∀ d, d ≠ dir → s'.wal !! d = s.wal !! d) (hL : ∀ d, d ≠ dir → Ls' !! d = Ls !! d)
    (hn : ¬ tornIn C Mr s Ls dir) : ∀ d, tornIn C Mr s Ls d → tornIn C Mr s' Ls' d := by
  intro d h
  by_cases e : d = dir
  · subst e; exact absurd h hn
  · exact tornIn_ne hs hL d e h

/-- `tornIn` off `dir` (the form `walLentRes_tt_key`/`_tt_lent` give with `fun d => d ≠ dir ∧ tornIn …`)
across a step that changes only `dir`. -/
theorem tornIn_off {C : WalCodec} {Mr : WalMarshal} {s s' : AbsDiskState} {Ls Ls' : GMap GoString WalLay}
    {dir : GoString} (hs : ∀ d, d ≠ dir → s'.wal !! d = s.wal !! d) (hL : ∀ d, d ≠ dir → Ls' !! d = Ls !! d) :
    ∀ d, (d ≠ dir ∧ tornIn C Mr s Ls d) → tornIn C Mr s' Ls' d :=
  fun d h => tornIn_ne hs hL d h.1 h.2

/-- `tornIn` across a step that replaces `dir`'s layout by one with the same `z0`, `cuts` and `old`
(a write, a sync without the zeroing: `tailLay`, `syncLay`), the WALs unchanged. -/
theorem tornIn_lay {C : WalCodec} {Mr : WalMarshal} {s : AbsDiskState} {Ls : GMap GoString WalLay}
    {dir : GoString} {lay lay' : WalLay} (hl : Ls !! dir = some lay)
    (hz : lay'.z0 = lay.z0) (hc : lay'.cuts = lay.cuts) (ho : lay'.old = lay.old)
    (hh : ∀ x, TornHandle C Mr x lay → TornHandle C Mr x lay') :
    ∀ d, tornIn C Mr s Ls d → tornIn C Mr s (<[dir := lay']> Ls) d := by
  intro d h
  by_cases e : d = dir
  · subst e
    obtain ⟨x, la, h1, h2, h3, h4⟩ := h
    rw [hl] at h2; cases h2
    exact ⟨x, lay', h1, GMap.lookup_insert _ _ _, h3.congr_lay hz hc ho, hh x h4⟩
  · exact tornIn_of_eq rfl (GMap.lookup_insert_ne _ _ (Ne.symm e)) h


/-- **The tail's handle is a hard stop** (F12 (D1), as `TornHandle`): the last segment's bytes, read from `z0` at the
chain's CRC, end at a hard stop with no `Type`-0 record (`HardRd`). At an exact tail they are `old` (so this is
`TailHard ∧ ¬ TailTorn`'s reading); a step that writes a lent tail's last segment refutes it (`Repair`'s truncate:
its bit's `TornAt`; its fsync and `ReadAll`'s unpend: what they read). -/
def HardHandle (C : WalCodec) (Mr : WalMarshal) (d : WalDur) (lay : WalLay) : Prop :=
  ∀ g, lay.segs.getLast? = some g →
    HardRd C (g.bs.map (·.1)) lay.z0 (chainEnd C 0#32 (recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts)))

theorem HardHandle.congr {C : WalCodec} {Mr : WalMarshal} {d d' : WalDur} {lay : WalLay}
    (hH : d'.H = d.H) (hmd : d'.metadata = d.metadata) (h : HardHandle C Mr d lay) :
    HardHandle C Mr d' lay := by
  have e' : recsOfSegs C Mr d'.metadata (segsOf (histM d') lay.cuts) =
      recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts) := by
    simp [histM, hH, hmd]
  unfold HardHandle; rw [e']; exact h

/-- `HardHandle` reads only the layout's `z0`, `cuts` and last segment. -/
theorem HardHandle.congr_lay {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay lay' : WalLay}
    (hz : lay'.z0 = lay.z0) (hc : lay'.cuts = lay.cuts) (hg : lay'.segs.getLast? = lay.segs.getLast?)
    (h : HardHandle C Mr d lay) : HardHandle C Mr d lay' := by
  intro g hg'; rw [hz, hc]; exact h g (hg ▸ hg')

/-- **The directories whose layout's reader ends at a hard stop and is not torn** (F12 (D1), 2026-12-10; the
condition of `walDecStopI`'s tag): `TailHard`, and not `TailTorn` (so a directory is never both torn and a hard
stop), and the handle's reading (`HardHandle`). As `tornIn`. -/
def hardIn (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay) (dir : GoString) :
    Prop :=
  ∃ d lay, s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ TailHard C Mr d lay ∧ ¬ TailTorn C Mr d lay ∧
    HardHandle C Mr d lay

/-- **An idle hard tail's handle is hard** (F12 (D1); `tornHandle_of_idle`'s twin, `hardRd_of_tailLast`). -/
theorem hardHandle_of_idle {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay : WalLay} {ents : Ents}
    (habs : WalAbsD C Mr d lay ents) (hi : TailIdle C Mr d lay) (hh : TailHard C Mr d lay)
    (hnt : ¬ TailTorn C Mr d lay) : HardHandle C Mr d lay := by
  intro g hg
  have h := hardRd_of_tailLast (habs.lastEx hi.1 g hg) hi.2.1 hh hnt
  rw [hh.1, ← hi.2.1]; exact h

theorem TailHard.congr {C : WalCodec} {Mr : WalMarshal} {d d' : WalDur} {lay : WalLay}
    (hH : d'.H = d.H) (hmd : d'.metadata = d.metadata) (h : TailHard C Mr d lay) :
    TailHard C Mr d' lay := by
  have e : segStream C Mr d' lay.cuts lay.cuts.length = segStream C Mr d lay.cuts lay.cuts.length := by
    simp [segStream, segRecs, histM, hH, hmd]
  have e' : recsOfSegs C Mr d'.metadata (segsOf (histM d') lay.cuts) =
      recsOfSegs C Mr d.metadata (segsOf (histM d) lay.cuts) := by
    simp [histM, hH, hmd]
  unfold TailHard; rw [e, e']; exact h

/-- `TailHard` reads only the layout's `z0`, `cuts` and `old`. -/
theorem TailHard.congr_lay {C : WalCodec} {Mr : WalMarshal} {d : WalDur} {lay lay' : WalLay}
    (hz : lay'.z0 = lay.z0) (hc : lay'.cuts = lay.cuts) (ho : lay'.old = lay.old) (h : TailHard C Mr d lay) :
    TailHard C Mr d lay' := by
  unfold TailHard; rw [hz, hc, ho]; exact h

/-- A directory whose layout is zeroed (F-Z) is not a hard stop (`tailZeros_not_tailHard`). -/
theorem not_hardIn_of_zeros {C : WalCodec} {Mr : WalMarshal} {s : AbsDiskState} {Ls : GMap GoString WalLay}
    {d : GoString} (h : ∀ lay, Ls !! d = some lay → TailZeros lay) : ¬ hardIn C Mr s Ls d := by
  rintro ⟨x, lay, -, h2, h3, -, -⟩; exact tailZeros_not_tailHard C Mr (h lay h2) h3

/-- A torn directory is not a hard stop. -/
theorem not_hardIn_of_tornIn {C : WalCodec} {Mr : WalMarshal} {s : AbsDiskState} {Ls : GMap GoString WalLay}
    {d : GoString} (h : tornIn C Mr s Ls d) : ¬ hardIn C Mr s Ls d := by
  rintro ⟨x, lay, h1, h2, -, h4, -⟩
  obtain ⟨x', lay', h1', h2', h3', -⟩ := h
  rw [h1] at h1'; cases h1'; rw [h2] at h2'; cases h2'
  exact h4 h3'

/-- A directory whose layout is zeroed (F-Z) is not torn (`tailZeros_not_tailTorn`). -/
theorem not_tornIn_of_zeros {C : WalCodec} {Mr : WalMarshal} {s : AbsDiskState} {Ls : GMap GoString WalLay}
    {d : GoString} (h : ∀ lay, Ls !! d = some lay → TailZeros lay) : ¬ tornIn C Mr s Ls d := by
  rintro ⟨x, lay, -, h2, h3, -⟩; exact tailZeros_not_tailTorn C Mr (h lay h2) h3

/-- **A clean directory's layout is zeroed** (`hNT`, WT-1's route (1); `walTornRes`'s clean condition): it has a
layout, with F-Z, which refutes `tornIn` (`not_tornIn_of_clean`). A directory with no WAL is not clean (a `Create`
there owes nothing). -/
def cleanZ (Ls : GMap GoString WalLay) (dir : GoString) : Prop := ∃ lay, Ls !! dir = some lay ∧ TailZeros lay

/-- A clean directory is not torn. -/
theorem not_tornIn_of_clean {C : WalCodec} {Mr : WalMarshal} {s : AbsDiskState} {Ls : GMap GoString WalLay}
    {d : GoString} (h : cleanZ Ls d) : ¬ tornIn C Mr s Ls d := by
  obtain ⟨la, hla, hz⟩ := h
  exact not_tornIn_of_zeros (fun lay hl => by rw [hla] at hl; cases hl; exact hz)

/-- F-Z depends only on `z0` and `old`. -/
theorem tailZeros_congr {lay lay' : WalLay} (hz : lay'.z0 = lay.z0) (ho : lay'.old = lay.old)
    (h : TailZeros lay) : TailZeros lay' := by
  intro b hb hl; rw [ho] at hl ⊢; exact h b (hz ▸ hb) hl

/-- `cleanZ` off the directories a step changes. -/
theorem cleanZ_of_eq {Ls Ls' : GMap GoString WalLay} {d : GoString} (hL : Ls' !! d = Ls !! d)
    (h : cleanZ Ls d) : cleanZ Ls' d := by
  obtain ⟨la, hla, hz⟩ := h; exact ⟨la, hL.trans hla, hz⟩

/-- `cleanZ` across a step that changes only `dir`, given it at `dir`. -/
theorem cleanZ_ne {Ls Ls' : GMap GoString WalLay} {dir : GoString}
    (hL : ∀ d, d ≠ dir → Ls' !! d = Ls !! d) (hz : cleanZ Ls dir → cleanZ Ls' dir) :
    ∀ d, cleanZ Ls d → cleanZ Ls' d := by
  intro d h
  by_cases e : d = dir
  · subst e; exact hz h
  · exact cleanZ_of_eq (hL d e) h

/-- `cleanZ` at `dir` across a layout with the same `z0` and `old`. -/
theorem cleanZ_lay {Ls : GMap GoString WalLay} {dir : GoString} {lay lay' : WalLay} (hl : Ls !! dir = some lay)
    (hz : lay'.z0 = lay.z0) (ho : lay'.old = lay.old) :
    ∀ d, cleanZ Ls d → cleanZ (<[dir := lay']> Ls) d :=
  cleanZ_ne (fun d e => GMap.lookup_insert_ne _ _ (Ne.symm e)) (fun h => by
    obtain ⟨la, hla, hz'⟩ := h; rw [hl] at hla; cases hla
    exact ⟨lay', GMap.lookup_insert _ _ _, tailZeros_congr hz ho hz'⟩)

/-- `cleanZ` at `dir` across a layout with F-Z. -/
theorem cleanZ_insert_zeros {Ls : GMap GoString WalLay} {dir : GoString} {lay' : WalLay} (hz : TailZeros lay') :
    ∀ d, cleanZ Ls d → cleanZ (<[dir := lay']> Ls) d :=
  cleanZ_ne (fun d e => GMap.lookup_insert_ne _ _ (Ne.symm e)) (fun _ => ⟨lay', GMap.lookup_insert _ _ _, hz⟩)

/-- `cleanZ` across a new directory's layout (`Create`: a directory with no WAL is not clean). -/
theorem cleanZ_insert_new {Ls : GMap GoString WalLay} {dir : GoString} {lay' : WalLay} (hl : Ls !! dir = none) :
    ∀ d, cleanZ Ls d → cleanZ (<[dir := lay']> Ls) d :=
  cleanZ_ne (fun d e => GMap.lookup_insert_ne _ _ (Ne.symm e)) (fun h => by
    obtain ⟨la, hla, -⟩ := h; rw [hl] at hla; cases hla)


/-- **The torn map's conditions** (`walTailsRes`'s `tt`): a torn directory is `tornIn`, a hard stop `hardIn`, a
clean one `cleanZ`. -/
def tornClean (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay) :
    TornTag → GoString → Prop
  | .torn => tornIn C Mr s Ls
  | .hard => hardIn C Mr s Ls
  | .clean => cleanZ Ls

/-- **`tt` with its bad directories (torn, hard stops) restricted to `P`**, its clean condition unchanged. -/
def tcIf (P : GoString → Prop) (tt : TornTag → GoString → Prop) : TornTag → GoString → Prop
  | .torn => fun d => P d ∧ tt .torn d
  | .hard => fun d => P d ∧ tt .hard d
  | .clean => tt .clean

theorem tcIf_bad {P : GoString → Prop} {tt : TornTag → GoString → Prop} {k : TornTag} {d : GoString}
    (hk : k ≠ .clean) : tcIf P tt k d ↔ P d ∧ tt k d := by
  cases k <;> simp_all [tcIf]

/-- **`tt` with `dir` out of the bad directories** (the form `walLentRes_tt_key`/`_tt_lent` give: a registered
directory is neither torn nor a hard stop, `TornReg`); its clean condition unchanged (a registered directory may be
clean). -/
def tcOff (dir : GoString) (tt : TornTag → GoString → Prop) : TornTag → GoString → Prop :=
  tcIf (fun d => d ≠ dir) tt

/-- A zeroed directory is neither torn nor a hard stop. -/
theorem not_bad_of_zeros {C : WalCodec} {Mr : WalMarshal} {s : AbsDiskState} {Ls : GMap GoString WalLay}
    {d : GoString} (h : ∀ lay, Ls !! d = some lay → TailZeros lay) :
    ∀ k, k ≠ .clean → ¬ tornClean C Mr s Ls k d := by
  intro k hk
  cases k
  · exact not_tornIn_of_zeros h
  · exact not_hardIn_of_zeros h
  · exact absurd rfl hk

/-- A clean directory is neither torn nor a hard stop. -/
theorem not_bad_of_clean {C : WalCodec} {Mr : WalMarshal} {s : AbsDiskState} {Ls : GMap GoString WalLay}
    {d : GoString} (h : cleanZ Ls d) : ∀ k, k ≠ .clean → ¬ tornClean C Mr s Ls k d := by
  obtain ⟨la, hla, hz⟩ := h
  exact not_bad_of_zeros (fun lay hl => by rw [hla] at hl; cases hl; exact hz)

/-- `tornClean` off the directories a step changes. -/
theorem tornClean_of_eq {C : WalCodec} {Mr : WalMarshal} {s s' : AbsDiskState} {Ls Ls' : GMap GoString WalLay}
    {d : GoString} (hs : s'.wal !! d = s.wal !! d) (hL : Ls' !! d = Ls !! d) :
    ∀ k, tornClean C Mr s Ls k d → tornClean C Mr s' Ls' k d := by
  intro k h
  cases k
  · exact tornIn_of_eq hs hL h
  · obtain ⟨x, lay, h1, h2, h3, h4, h5⟩ := h; exact ⟨x, lay, hs ▸ h1, hL ▸ h2, h3, h4, h5⟩
  · exact cleanZ_of_eq hL h

/-- `tornClean` off the one directory a step changes. -/
theorem tornClean_ne {C : WalCodec} {Mr : WalMarshal} {s s' : AbsDiskState} {Ls Ls' : GMap GoString WalLay}
    {dir : GoString} (hs : ∀ d, d ≠ dir → s'.wal !! d = s.wal !! d) (hL : ∀ d, d ≠ dir → Ls' !! d = Ls !! d) :
    ∀ k d, d ≠ dir → tornClean C Mr s Ls k d → tornClean C Mr s' Ls' k d :=
  fun k d e h => tornClean_of_eq (hs d e) (hL d e) k h

/-- `tornClean`'s bad directories across a step that changes only `dir`, where `dir` was not bad. -/
theorem tornClean_ne' {C : WalCodec} {Mr : WalMarshal} {s s' : AbsDiskState} {Ls Ls' : GMap GoString WalLay}
    {dir : GoString} (hs : ∀ d, d ≠ dir → s'.wal !! d = s.wal !! d) (hL : ∀ d, d ≠ dir → Ls' !! d = Ls !! d)
    (hn : ∀ k, k ≠ .clean → ¬ tornClean C Mr s Ls k dir) :
    ∀ k, k ≠ .clean → ∀ d, tornClean C Mr s Ls k d → tornClean C Mr s' Ls' k d := by
  intro k hk d h
  by_cases e : d = dir
  · subst e; exact absurd h (hn k hk)
  · exact tornClean_ne hs hL k d e h

/-- `tornClean`'s bad directories off `dir` (`tcOff`) across a step that changes only `dir`. -/
theorem tornClean_off {C : WalCodec} {Mr : WalMarshal} {s s' : AbsDiskState} {Ls Ls' : GMap GoString WalLay}
    {dir : GoString} (hs : ∀ d, d ≠ dir → s'.wal !! d = s.wal !! d) (hL : ∀ d, d ≠ dir → Ls' !! d = Ls !! d) :
    ∀ k, k ≠ .clean → ∀ d, tcOff dir (tornClean C Mr s Ls) k d → tornClean C Mr s' Ls' k d := by
  intro k hk d h
  rw [tcOff, tcIf_bad hk] at h
  exact tornClean_ne hs hL k d h.1 h.2

/-- `tornClean`'s bad directories across a step that replaces `dir`'s layout by one with the same `z0`, `cuts` and
`old` (a write, a sync without the zeroing: `tailLay`, `syncLay`), the WALs unchanged. -/
theorem tornClean_lay {C : WalCodec} {Mr : WalMarshal} {s : AbsDiskState} {Ls : GMap GoString WalLay}
    {dir : GoString} {lay lay' : WalLay} (hl : Ls !! dir = some lay)
    (hz : lay'.z0 = lay.z0) (hc : lay'.cuts = lay.cuts) (ho : lay'.old = lay.old)
    (hh : ∀ x, TornHandle C Mr x lay → TornHandle C Mr x lay')
    (hhh : ∀ x, HardHandle C Mr x lay → HardHandle C Mr x lay') :
    ∀ k, k ≠ .clean → ∀ d, tornClean C Mr s Ls k d → tornClean C Mr s (<[dir := lay']> Ls) k d := by
  intro k hk d h
  cases k
  · exact tornIn_lay hl hz hc ho hh d h
  · by_cases e : d = dir
    · subst e
      obtain ⟨x, la, h1, h2, h3, h4, h5⟩ := h
      rw [hl] at h2; cases h2
      exact ⟨x, lay', h1, GMap.lookup_insert _ _ _, h3.congr_lay hz hc ho,
        fun h' => h4 (h'.congr_lay hz.symm hc.symm ho.symm), hhh x h5⟩
    · exact tornClean_of_eq rfl (GMap.lookup_insert_ne _ _ (Ne.symm e)) .hard h
  · exact absurd rfl hk

/-- **The torn incarnations in the invariant** (W1 Type bytes, stage 1, design §9.5, §15.3; F12 (D1), design C):
their authority (`walTornAuth`), `TornReg` of the registered tails `T` and the lent ones `M` over the bad directories
`S`, the torn ones `Tc` and the hard stops `Hc` (disjoint), so a lent kind-`true` token's bit is set exactly for a bad
directory; every torn directory satisfies `tt .torn` (`walTailsRes` passes `tornIn`: `TornOk`), every hard stop
`tt .hard`, every clean one `tt .clean`. A step keeps it by `walTornRes_change` with its side conditions. -/
def walTornRes (T : GMap GoString GName) (M : GMap GoString (LentE))
    (tt : TornTag → GoString → Prop) : IProp GF :=
  iprop(∃ Tc Hc Cc S : GSet GoString, walTornAuth (W := W) Tc Hc Cc ∗
    ⌜(∀ d, d ∈ S ↔ d ∈ Tc ∨ d ∈ Hc) ∧ (∀ dir ∈ Tc, tt .torn dir) ∧ TornReg T M S ∧
      (∀ dir ∈ Cc, tt .clean dir) ∧ (∀ dir ∈ Hc, tt .hard dir) ∧ (∀ dir ∈ Hc, dir ∉ Tc)⌝)

omit G L in
instance walTornRes_timeless (T : GMap GoString GName) (M : GMap GoString (LentE)) :
    Timeless (walTornRes (W := W) T M tt) := by
  unfold walTornRes; infer_instance

omit G L in
/-- **A step keeps the torn incarnations** when it keeps `TornReg` over the bad directories `S` (each with a bad tag
`tt k`) and their bad tags (`h`), and `tt .clean` (`hc`, by default the same predicate). -/
theorem walTornRes_change (T T' : GMap GoString GName) (M M' : GMap GoString (LentE))
    (tt' : TornTag → GoString → Prop)
    (h : ∀ S : GSet GoString, TornReg T M S → (∀ d ∈ S, ∃ k, k ≠ .clean ∧ tt k d) →
      TornReg T' M' S ∧ ∀ k, k ≠ .clean → ∀ d ∈ S, tt k d → tt' k d)
    (hc : ∀ d, tt .clean d → tt' .clean d := by intro d h; exact h) :
    walTornRes (W := W) T M tt ⊢ walTornRes (W := W) T' M' tt' := by
  unfold walTornRes
  iintro ⟨%Tc, %Hc, %Cc, %S, Ha, %h0⟩
  iexists Tc, Hc, Cc, S
  iframe Ha
  ipureintro
  obtain ⟨hS, hT, hr, hC, hH, hd⟩ := h0
  have h1 := h S hr (fun d hd => ((hS d).1 hd).elim (fun h => ⟨.torn, by simp, hT d h⟩)
    (fun h => ⟨.hard, by simp, hH d h⟩))
  exact ⟨hS, fun d hd => h1.2 .torn (by simp) d ((hS d).2 (.inl hd)) (hT d hd), h1.1,
    fun d hd => hc d (hC d hd), fun d hd => h1.2 .hard (by simp) d ((hS d).2 (.inr hd)) (hH d hd), hd⟩

omit G L in
/-- **A step that keeps `tt` and `TornReg`** keeps the torn incarnations. -/
theorem walTornRes_reg (T T' : GMap GoString GName) (M M' : GMap GoString (LentE))
    (h : ∀ S : GSet GoString, TornReg T M S → (∀ d ∈ S, ∃ k, k ≠ .clean ∧ tt k d) → TornReg T' M' S) :
    walTornRes (W := W) T M tt ⊢ walTornRes (W := W) T' M' tt :=
  walTornRes_change T T' M M' tt (fun S hr ht => ⟨h S hr ht, fun _ _ _ _ h => h⟩)

omit G L in
/-- **A step that keeps `T`, `M` and `tt`** keeps the torn incarnations. -/
theorem walTornRes_same (T : GMap GoString GName) (M : GMap GoString (LentE)) :
    walTornRes (W := W) T M tt ⊢ walTornRes (W := W) T M tt :=
  walTornRes_reg T T M M (fun _ h _ => h)

omit G L in
/-- **The torn incarnations across a bump of the incarnations** (`walTornAuth_bump`): the torn, hard and clean
directories are those whose incarnation the bump kept (so a bumped `dir`, `Create`/`Discard`, leaves them). -/
theorem walTornRes_bump (T : GMap GoString GName) (M : GMap GoString (LentE))
    (hM : ∀ d γ k t, M !! d ≠ some (γ, k, true, true, t)) :
    walTornRes (W := W) T M tt ⊢ ∃ I : GMap GoString Nat, walIncS (W := W) I ∗
      ∀ I' : GMap GoString Nat, ⌜∀ d, incOf I d ≤ incOf I' d⌝ -∗ walIncS (W := W) I' -∗
        walTornRes (W := W) T M (fun b d => incOf I' d = incOf I d ∧ tt b d) := by
  unfold walTornRes
  iintro ⟨%Tc, %Hc, %Cc, %S, Ha, %h⟩
  icases walTornAuth_bump Tc Hc Cc $$ Ha with ⟨%I, HI, Ha⟩
  iexists I
  iframe HI
  iintro %I' %hI HI'
  have hmemS : ∀ (S : GSet GoString) d, d ∈ GMap.filter (fun d (_ : Unit) => decide (incOf I' d = incOf I d)) S ↔
      (incOf I' d = incOf I d ∧ d ∈ S) := by
    intro S d
    rw [GMap.mem_iff, GMap.mem_iff, GMap.lookup_filter]
    cases hx : S !! d with
    | none => simp
    | some u => cases u; simp [Option.filter]
  have hp := And.intro hI (And.intro (hmemS Tc) (And.intro (hmemS Hc) (hmemS Cc)))
  ihave Hb := Ha $$ %I' %(GMap.filter (fun d (_ : Unit) => decide (incOf I' d = incOf I d)) Tc)
    %(GMap.filter (fun d (_ : Unit) => decide (incOf I' d = incOf I d)) Hc)
    %(GMap.filter (fun d (_ : Unit) => decide (incOf I' d = incOf I d)) Cc) %hp HI'
  iexists _, _, _, GMap.filter (fun d (_ : Unit) => decide (incOf I' d = incOf I d)) S
  iframe Hb
  ipureintro
  obtain ⟨hS, hT, hr, hC, hH, hdj⟩ := h
  refine ⟨fun d => ?_, fun d hd => ⟨((hmemS Tc d).1 hd).1, hT d ((hmemS Tc d).1 hd).2⟩,
    fun d => ⟨fun hd => (hr d).1 ((hmemS S d).1 hd).2, fun γ k t hk => absurd hk (hM d γ k t)⟩,
    fun d hd => ⟨((hmemS Cc d).1 hd).1, hC d ((hmemS Cc d).1 hd).2⟩,
    fun d hd => ⟨((hmemS Hc d).1 hd).1, hH d ((hmemS Hc d).1 hd).2⟩,
    fun d hd ht => hdj d ((hmemS Hc d).1 hd).2 ((hmemS Tc d).1 ht).2⟩
  rw [hmemS S d, hmemS Tc d, hmemS Hc d, hS d]
  exact ⟨fun ⟨a, b⟩ => b.imp (⟨a, ·⟩) (⟨a, ·⟩), fun h => h.elim (fun ⟨a, b⟩ => ⟨a, .inl b⟩) (fun ⟨a, b⟩ => ⟨a, .inr b⟩)⟩

omit G L in
/-- `TornReg` gains a directory with no tail registered. -/
theorem TornReg.insert {T : GMap GoString GName} {M : GMap GoString (LentE)} {Tc : GSet GoString}
    {dir : GoString} (h : TornReg T M Tc) (hT : T !! dir = none) : TornReg T M (<[dir := ()]> Tc) := by
  intro d
  refine ⟨fun hd => ?_, fun γ k t hk => (gset_mem_insert Tc dir d).2 (Or.inr ((h d).2 γ k t hk))⟩
  rcases (gset_mem_insert Tc dir d).1 hd with rfl | hd
  · exact Or.inl hT
  · exact (h d).1 hd

omit G L in
/-- **A torn directory recorded** (`ValidSnapshotEntries`' pin, design §15.3; `walTornAuth_insert`): with no
tail registered for `dir` (`T !! dir = none`, the lock held) and `tt .torn dir`, `dir` joins `Tc` (and the bad set):
`TornReg`'s first half holds for `dir` by `T`, its second only gains members. -/
theorem walTornRes_insert (T : GMap GoString GName) (M : GMap GoString (LentE))
    (dir : GoString) (I : GMap GoString Nat) (hT : T !! dir = none) (htt : tt .torn dir)
    (hx : tt .clean dir → tt .torn dir → False) (hxh : tt .hard dir → tt .torn dir → False) :
    ⊢ walTornRes (W := W) T M tt -∗ walIncQ (W := W) I ==∗
      walTornRes (W := W) T M tt ∗ walTornI (W := W) dir (incOf I dir) ∗ walIncQ (W := W) I := by
  unfold walTornRes
  iintro ⟨%Tc, %Hc, %Cc, %S, Ha, %h⟩ HI
  obtain ⟨hS, hTt, hr, hC, hH, hd⟩ := h
  imod walTornAuth_insert Tc Hc Cc dir I (fun hc => hx (hC dir hc) htt) (fun hh => hxh (hH dir hh) htt)
    $$ Ha HI with ⟨Ha, Ht, HI⟩
  imodintro
  iframe Ht HI
  iexists <[dir := ()]> Tc, Hc, Cc, <[dir := ()]> S
  iframe Ha
  ipureintro
  refine ⟨fun d => ?_, fun d hd => ?_, hr.insert hT, hC, hH, fun d hdh hdt => ?_⟩
  · rw [gset_mem_insert, gset_mem_insert, hS d]; exact or_assoc.symm
  · rcases (gset_mem_insert Tc dir d).1 hd with rfl | hd
    · exact htt
    · exact hTt d hd
  · rcases (gset_mem_insert Tc dir d).1 hdt with rfl | hdt
    · exact hxh (hH d hdh) htt
    · exact hd d hdh hdt

omit G L in
/-- **A hard stop recorded** (F12 (D1), `Unsaved`'s pin; `walTornAuth_insertHard`): with no tail registered for
`dir` (`T !! dir = none`, the lock held) and `tt .hard dir`, `dir` joins `Hc` (and the bad set). -/
theorem walTornRes_insertHard (T : GMap GoString GName) (M : GMap GoString (LentE))
    (dir : GoString) (I : GMap GoString Nat) (hT : T !! dir = none) (htt : tt .hard dir)
    (hx : tt .clean dir → tt .hard dir → False) (hxt : tt .torn dir → tt .hard dir → False) :
    ⊢ walTornRes (W := W) T M tt -∗ walIncQ (W := W) I ==∗
      walTornRes (W := W) T M tt ∗ walDecStopI (W := W) dir (incOf I dir) ∗ walIncQ (W := W) I := by
  unfold walTornRes
  iintro ⟨%Tc, %Hc, %Cc, %S, Ha, %h⟩ HI
  obtain ⟨hS, hTt, hr, hC, hH, hd⟩ := h
  imod walTornAuth_insertHard Tc Hc Cc dir I (fun hc => hx (hC dir hc) htt) (fun ht => hxt (hTt dir ht) htt)
    $$ Ha HI with ⟨Ha, Ht, HI⟩
  imodintro
  iframe Ht HI
  iexists Tc, <[dir := ()]> Hc, Cc, <[dir := ()]> S
  iframe Ha
  ipureintro
  refine ⟨fun d => ?_, hTt, hr.insert hT, hC, fun d hd' => ?_, fun d hd' hdt => ?_⟩
  · rw [gset_mem_insert, gset_mem_insert, hS d]; exact or_left_comm
  · rcases (gset_mem_insert Hc dir d).1 hd' with rfl | hd'
    · exact htt
    · exact hH d hd'
  · rcases (gset_mem_insert Hc dir d).1 hd' with rfl | hd'
    · exact hxt (hTt d hdt) htt
    · exact hd d hd' hdt

omit G L in
/-- **A clean directory recorded** (`hNT`, WT-1's route (1); `walTornAuth_mint`): `dir` with `tt .clean dir` and
neither `tt .torn` nor `tt .hard` (its F-Z refutes them) joins `Cc`, at the incarnation of a share `I`, with its
persistent element. -/
theorem walTornRes_mint (T : GMap GoString GName) (M : GMap GoString (LentE))
    (dir : GoString) (I : GMap GoString Nat) (hc : tt .clean dir) (hx : ∀ k, k ≠ .clean → tt k dir → False) :
    ⊢ walTornRes (W := W) T M tt -∗ walIncQ (W := W) I ==∗
      walTornRes (W := W) T M tt ∗ walCleanI (W := W) dir (incOf I dir) ∗ walIncQ (W := W) I := by
  unfold walTornRes
  iintro ⟨%Tc, %Hc, %Cc, %S, Ha, %h⟩ HI
  obtain ⟨hS, hTt, hr, hC, hH, hd⟩ := h
  have hh : dir ∉ Hc := fun hd => hx .hard (by simp) (hH dir hd)
  imod walTornAuth_mint Tc Hc Cc dir I (fun ht => hx .torn (by simp) (hTt dir ht)) hh $$ Ha HI
    with ⟨Ha, Ht, HI⟩
  imodintro
  iframe Ht HI
  iexists Tc, Hc, <[dir := ()]> Cc, S
  iframe Ha
  ipureintro
  refine ⟨hS, hTt, hr, fun d hd => ?_, hH, hd⟩
  rcases (gset_mem_insert Cc dir d).1 hd with rfl | hd
  · exact hc
  · exact hC d hd

/-- (TORN step 3) **The pre-crash histories tied to the layouts**: a layout whose old tail has a target
(`oldTgt`, the records the reader may accept past a torn head) has its `pre` recorded for its directory; and
(#92 D22, (A'), 2026-12-10) every layout's `pre` is recorded for its directory or is `[]` (`Create`'s), whether its
old tail has a target or not, so that a crash through a pending cut's alternative layout (`AltOk`: the same `pre`,
an old target the cut layout no longer has) mints a pre-crash history the old generation recorded
(`walCrashPre`). -/
def PreTie (P : GMap GoString (List (WalOpG WalEnt))) (Ls : GMap GoString WalLay) : Prop :=
  ∀ d lay, Ls !! d = some lay → (oldTgt lay ≠ [] → P !! d = some lay.pre) ∧ (lay.pre = [] ∨ P !! d = some lay.pre)

theorem PreTie.tgt {P : GMap GoString (List (WalOpG WalEnt))} {Ls : GMap GoString WalLay} (h : PreTie P Ls)
    {d : GoString} {lay : WalLay} (hl : Ls !! d = some lay) (ht : oldTgt lay ≠ []) : P !! d = some lay.pre :=
  (h d lay hl).1 ht

/-- **Every layout's `pre` is new (`[]`) or a layout's of the same directory before**: what `PreTie`'s second
part needs of a change of the layouts (#92 D22, (A')). -/
def PreKeep (Ls : GMap GoString WalLay) (dir : GoString) (lay' : WalLay) : Prop :=
  lay'.pre = [] ∨ ∃ lay, Ls !! dir = some lay ∧ lay'.pre = lay.pre

theorem preKeep_same {Ls : GMap GoString WalLay} {dir : GoString} {lay lay' : WalLay}
    (hl : Ls !! dir = some lay) (hp : lay'.pre = lay.pre) : PreKeep Ls dir lay' :=
  Or.inr ⟨lay, hl, hp⟩

/-- (I-W, option (A), WAL lead 39) **Every layout of a directory of `Z` has `pre = []`** (`walPreZ`'s authority; the
elements are `[]`). -/
def PreZ (Z : GMap GoString (List (WalOpG WalEnt))) (Ls : GMap GoString WalLay) : Prop :=
  ∀ d h, Z !! d = some h → h = [] ∧ ∀ lay, Ls !! d = some lay → lay.pre = []

/-- (TORN step 3) **The pre-crash histories' authority, tied to the layouts** (`walLentRes`' conjunct); (option (A),
WAL lead 39) and `walPreZ`'s authority, the directories whose layouts have `pre = []` (`PreZ`). -/
def walPreRes (Ls : GMap GoString WalLay) : IProp GF :=
  iprop((∃ P : GMap GoString (List (WalOpG WalEnt)), walPreAuth (W := W) P ∗ ⌜PreTie P Ls⌝) ∗
    ∃ Z : GMap GoString (List (WalOpG WalEnt)), walPreZAuth (W := W) Z ∗ ⌜PreZ Z Ls⌝)

omit G L in
instance walPreRes_timeless (Ls : GMap GoString WalLay) : Timeless (walPreRes (W := W) Ls) := by
  unfold walPreRes; infer_instance

theorem oldTgt_ne {lay : WalLay} (h : oldTgt lay ≠ []) : ¬ TailZeros lay ∧ lay.tgt ≠ [] := by
  unfold oldTgt at h
  by_cases hz : TailZeros lay
  · rw [if_pos hz] at h; exact absurd rfl h
  · rw [if_neg hz] at h; exact ⟨hz, h⟩

/-- (TORN step 3) **A change of the layouts keeps the tie**: each layout with an old target was one with an old
target and the same `pre`. -/
def PreMono (Ls Ls' : GMap GoString WalLay) : Prop :=
  (∀ d lay', Ls' !! d = some lay' → oldTgt lay' ≠ [] → ∃ lay, Ls !! d = some lay ∧ oldTgt lay ≠ [] ∧ lay'.pre = lay.pre) ∧
  ∀ d lay', Ls' !! d = some lay' → PreKeep Ls d lay'

theorem preMono_insert_same {Ls : GMap GoString WalLay} {dir : GoString} {lay lay' : WalLay}
    (hl : Ls !! dir = some lay) (hz : TailZeros lay → TailZeros lay') (ht : lay'.tgt = lay.tgt)
    (hp : lay'.pre = lay.pre) : PreMono Ls (<[dir := lay']> Ls) := by
  refine ⟨fun d la' hla' ht' => ?_, fun d la' hla' => ?_⟩
  · by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla'; cases hla'
      obtain ⟨hnz, hnt⟩ := oldTgt_ne ht'
      refine ⟨lay, hl, ?_, hp⟩
      unfold oldTgt; rw [if_neg (fun h => hnz (hz h)), ← ht]; exact hnt
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla'
      exact ⟨la', hla', ht', rfl⟩
  · by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla'; cases hla'; exact preKeep_same hl hp
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla'; exact preKeep_same hla' rfl

theorem preMono_insert_nt {Ls : GMap GoString WalLay} {dir : GoString} {lay' : WalLay}
    (hz : oldTgt lay' = []) (hk : PreKeep Ls dir lay') : PreMono Ls (<[dir := lay']> Ls) := by
  refine ⟨fun d la' hla' ht' => ?_, fun d la' hla' => ?_⟩
  · by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla'; cases hla'; exact absurd hz ht'
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla'
      exact ⟨la', hla', ht', rfl⟩
  · by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla'; cases hla'; exact hk
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla'; exact preKeep_same hla' rfl

theorem preMono_delete (Ls : GMap GoString WalLay) (dir : GoString) : PreMono Ls (GMap.delete dir Ls) := by
  refine ⟨fun d lay' hl ht => ?_, fun d lay' hl => ?_⟩
  · by_cases e : d = dir
    · subst e; rw [GMap.lookup_delete_eq] at hl; cases hl
    · rw [GMap.lookup_delete_ne _ (Ne.symm e)] at hl; exact ⟨lay', hl, ht, rfl⟩
  · by_cases e : d = dir
    · subst e; rw [GMap.lookup_delete_eq] at hl; cases hl
    · rw [GMap.lookup_delete_ne _ (Ne.symm e)] at hl; exact preKeep_same hl rfl

theorem preMono_refl (Ls : GMap GoString WalLay) : PreMono Ls Ls :=
  ⟨fun _ lay' hl ht => ⟨lay', hl, ht, rfl⟩, fun _ _ hl => preKeep_same hl rfl⟩

omit G L in
theorem walPreRes_mono (Ls Ls' : GMap GoString WalLay) (h : PreMono Ls Ls') :
    walPreRes (W := W) Ls ⊢ walPreRes (W := W) Ls' := by
  unfold walPreRes
  iintro ⟨⟨%P, Ha, %hP⟩, %Z, Hz, %hZ⟩
  isplitl [Ha]
  · iexists P
    iframe Ha
    ipureintro
    intro d lay' hl'
    refine ⟨fun ht' => ?_, ?_⟩
    · obtain ⟨lay, hl, ht, hp⟩ := h.1 d lay' hl' ht'
      rw [hp]; exact hP.tgt hl ht
    · rcases h.2 d lay' hl' with hp | ⟨lay, hl, hp⟩
      · exact Or.inl hp
      · rw [hp]; exact (hP d lay hl).2
  iexists Z
  iframe Hz
  ipureintro
  intro d x hx
  refine ⟨(hZ d x hx).1, fun lay' hl' => ?_⟩
  rcases h.2 d lay' hl' with hp | ⟨lay, hl, hp⟩
  · exact hp
  · rw [hp]; exact (hZ d x hx).2 lay hl

theorem oldTgt_nil {lay : WalLay} (h : lay.tgt = []) : oldTgt lay = [] := by
  unfold oldTgt; split <;> simp [h]

/-- **The lent tails** (I3b, `wal-tc14`): the authority of `walLentTokB`'s map, and for each lent
directory its tail's key (`walTailKey`, out of the handle's reach while lent), the tail registered
and its `old` as long as recorded; and F-Z of every registered tail not registered, not yet zeroed
(`ZerosOk`, `wal-tc15`). A framed conjunct of `walTailsRes`: a step that keeps every layout's `old`
(`tailLay`, the resizes, appends) carries it unchanged (`walLentRes_insert_same`); one that changes the
tail's `old` (a cut, the window's fdatasync) or removes the tail (`Close`) holds the key, so the tail is
not lent (`walLentRes_insert_key`, `walLentRes_unreg`), or turns a pending tail's token into the key
(`walLentRes_unpend`). -/
def walLentRes (T : GMap GoString GName) (Ls : GMap GoString WalLay) (tt : TornTag → GoString → Prop) : IProp GF :=
  iprop(∃ M : GMap GoString (LentE), walLentAuth (W := W) M ∗ ⌜ZerosOk T Ls M⌝ ∗
    ⌜IdleZ0 T Ls⌝ ∗ walTornRes (W := W) T M tt ∗ walPreRes (W := W) Ls ∗
    [∗map] dir ↦ x ∈ M, ⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)

instance walLentRes_timeless (T : GMap GoString GName) (Ls : GMap GoString WalLay) :
    Timeless (walLentRes (W := W) T Ls tt) := by
  unfold walLentRes walTailKey
  letI := walAllG (W := W)
  infer_instance

theorem walLentRes_init (T : GMap GoString GName) (Ls : GMap GoString WalLay)
    (hz : ∀ dir lay, T !! dir ≠ none → Ls !! dir = some lay → TailZeros lay) (hz0 : IdleZ0 T Ls)
    (Tb Cc : GSet GoString) (ht : ∀ d ∈ Tb, tt .torn d) (hTb : ∀ d ∈ Tb, T !! d = none)
    (hc : ∀ d ∈ Cc, tt .clean d) :
    walLentAuth (W := W) ∅ ∗ walTornAuth (W := W) Tb ∅ Cc ∗ walPreRes (W := W) Ls ⊢ walLentRes (W := W) T Ls tt := by
  unfold walLentRes
  iintro ⟨Ha, Htz, Hpr⟩
  iexists ∅
  iframe Ha
  isplitr
  · ipureintro; exact fun dir lay hT hl _ => Or.inl (hz dir lay hT hl)
  isplitr
  · ipureintro; exact hz0
  isplitl [Htz]
  · unfold walTornRes; iexists Tb, ∅, Cc, Tb; iframe Htz; ipureintro
    exact ⟨fun d => by simp [GMap.not_elem_of_empty], ht,
      fun d => ⟨fun h => Or.inl (hTb d h), fun γ k t h => by rw [GMap.lookup_empty] at h; cases h⟩, hc,
      fun d h => absurd h (GMap.not_elem_of_empty d), fun d h => absurd h (GMap.not_elem_of_empty d)⟩
  iframe Hpr
  iapply BigSepM.bigSepM_empty.2; iempintro

/-- The lent tails' entries under a change of the registrations and layouts that keeps each lent one
and F-Z of each registered tail. -/
theorem walLentRes_mono (T T' : GMap GoString GName) (Ls Ls' : GMap GoString WalLay)
    (h : ∀ dir x, LentOkT T Ls dir x → LentOkT T' Ls' dir x)
    (hz : ∀ dir lay', T' !! dir ≠ none → Ls' !! dir = some lay' →
      ∃ lay, T !! dir ≠ none ∧ Ls !! dir = some lay ∧ (TailZeros lay → TailZeros lay') ∧
        (TailPend lay → TailZeros lay' ∨ TailPend lay'))
    (hz0 : IdleZ0 T Ls → IdleZ0 T' Ls') (hTT : ∀ d, T !! d = none → T' !! d = none)
    (hpre : PreMono Ls Ls') :
    walLentRes (W := W) T Ls tt ⊢ walLentRes (W := W) T' Ls' tt := by
  unfold walLentRes
  iintro ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  iexists M
  iframe Ha
  isplitr
  · ipureintro
    intro dir lay' hT hl hp
    obtain ⟨lay, hT0, hl0, himp, himp'⟩ := hz dir lay' hT hl
    rcases HZ dir lay hT0 hl0 hp with h | ⟨hM, h⟩
    · exact Or.inl (himp h)
    · exact (himp' h).elim Or.inl (fun h' => Or.inr ⟨hM, h'⟩)
  isplitr
  · ipureintro; exact hz0 HI
  isplitl [Htr]
  · iapply walTornRes_reg _ _ _ _ (fun S hr _ => fun d => ⟨fun hd => ((hr d).1 hd).imp (hTT d) id, (hr d).2⟩) $$ Htr
  isplitl [Hpr]
  · iapply walPreRes_mono Ls Ls' hpre $$ Hpr
  iapply BigSepM.bigSepM_mono (fun {k x} _ => ?_) $$ Hm
  iintro ⟨%hk, Hk⟩
  iframe Hk
  ipureintro; exact h k x hk

/-- **A layout replaced, its `old` as long, F-Z kept, `TailPend` kept or turned into F-Z if registered** (any step
but a cut and the window's fdatasync), F-Z or `RepOld` kept if registered (`hr`: only a tail
registered, not yet zeroed, needs it; `walLentRes_insert_sameL` for the other lent ones). -/
theorem walLentRes_insert_same (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (lay lay' : WalLay) (hl : Ls !! dir = some lay) (ho : lay'.old.length = lay.old.length)
    (hz : TailZeros lay → TailZeros lay')
    (hp : T !! dir ≠ none → TailPend lay → TailZeros lay' ∨ TailPend lay')
    (hz0 : T !! dir = none → TailZ0 lay → TailZ0 lay')
    (hr : T !! dir ≠ none → TailZeros lay ∨ RepOld lay → TailZeros lay' ∨ RepOld lay')
    (ht : lay'.tgt = lay.tgt := by rfl) (hpre : lay'.pre = lay.pre := by rfl) :
    walLentRes (W := W) T Ls tt ⊢ walLentRes (W := W) T (<[dir := lay']> Ls) tt := by
  refine walLentRes_mono T T Ls _ (fun d x ⟨⟨hT, la, hla, hk, hkr⟩, htg⟩ => ⟨⟨hT, ?_⟩, ?_⟩)
    (fun d la' hT hla' => ?_) (fun HI d la' hT hla' => ?_) (fun _ h => h) (preMono_insert_same hl hz ht hpre)
  · by_cases e : d = dir
    · subst e; rw [hl] at hla; cases hla
      exact ⟨lay', GMap.lookup_insert _ _ _, by rw [ho, hk],
        fun h => hr (by rw [hT]; simp) (hkr h)⟩
    · exact ⟨la, by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hla, hk, hkr⟩
  · by_cases e : d = dir
    · subst e; exact LentTgt.insert_eq hl ht htg
    · exact LentTgt.insert_ne e htg
  · by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla'; cases hla'
      exact ⟨lay, hT, hl, hz, hp hT⟩
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla'
      exact ⟨la', hT, hla', id, Or.inr⟩
  · by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla'; cases hla'
      exact hz0 hT (HI d lay hT hl)
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla'
      exact HI d la' hT hla'

/-- **A new directory's layout** (`Create`), with F-Z if registered. -/
theorem walLentRes_insert_new (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (lay' : WalLay) (hl : Ls !! dir = none) (hz : T !! dir ≠ none → TailZeros lay')
    (hz0 : T !! dir = none → TailZ0 lay') (hnt : oldTgt lay' = []) (hk : PreKeep Ls dir lay') :
    walLentRes (W := W) T Ls tt ⊢ walLentRes (W := W) T (<[dir := lay']> Ls) tt := by
  unfold walLentRes
  iintro ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  iexists M
  iframe Ha
  isplitr
  · ipureintro
    intro d la hT hla hp
    by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla; cases hla; exact Or.inl (hz hT)
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla; exact HZ d la hT hla hp
  isplitr
  · ipureintro
    intro d la hT hla
    by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla; cases hla; exact hz0 hT
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla; exact HI d la hT hla
  isplitl [Htr]
  · iapply walTornRes_same $$ Htr
  isplitl [Hpr]
  · iapply walPreRes_mono Ls _ (preMono_insert_nt hnt hk) $$ Hpr
  iapply BigSepM.bigSepM_mono (fun {k x} _ => ?_) $$ Hm
  iintro ⟨%hk, Hk⟩
  iframe Hk
  ipureintro
  obtain ⟨⟨hT, la, hla, hlen⟩, htg⟩ := hk
  have e : k ≠ dir := by rintro rfl; rw [hl] at hla; cases hla
  exact ⟨⟨hT, la, by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hla, hlen⟩, LentTgt.insert_ne e htg⟩

/-- **The holder of a tail's key: the tail is not lent.** -/
theorem walLentRes_notLent (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) :
    ⊢ walTailKey (W := W) dir γ -∗ walLentRes (W := W) T Ls tt -∗
      ∃ M : GMap GoString (LentE), ⌜M !! dir = none ∧ ZerosOk T Ls M ∧ IdleZ0 T Ls⌝ ∗
        walTailKey (W := W) dir γ ∗ walLentAuth (W := W) M ∗ walTornRes (W := W) T M tt ∗ walPreRes (W := W) Ls ∗
        [∗map] dir ↦ x ∈ M, ⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1 := by
  unfold walLentRes
  iintro Hk ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  cases hM : M !! dir with
  | none => iexists M; iframe Hk Ha Htr Hpr Hm; ipureintro; exact ⟨hM, HZ, HI⟩
  | some x =>
    ihave ⟨⟨-, Hk'⟩, -⟩ := (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (x : LentE) =>
      iprop(⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)) hM).1 $$ Hm
    iexfalso
    iapply walTailKey_excl $$ Hk Hk'

/-- **F-Z of the tail of the key's holder** (I3b, `wal-tc15`): the tail is neither lent nor pending. -/
theorem walLentRes_zeros (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) :
    ⊢ walTailKey (W := W) dir γ -∗ walLentRes (W := W) T Ls tt -∗
      ⌜∀ lay, T !! dir ≠ none → Ls !! dir = some lay → TailZeros lay⌝ ∗ walTailKey (W := W) dir γ ∗
        walLentRes (W := W) T Ls tt := by
  iintro Hk HL
  icases walLentRes_notLent T Ls dir γ $$ Hk HL with ⟨%M, %hM, Hk, Ha, Htr, Hpr, Hm⟩
  iframe Hk
  isplitr
  · ipureintro
    intro lay hT hl
    exact hM.2.1.zeros hT hl hM.1
  unfold walLentRes
  iexists M
  iframe Ha Htr Hpr Hm
  ipureintro; exact hM.2

/-- `ZerosOk`'s fact at a directory whose lent entry is unchanged. -/
theorem zerosOr_congr {M M' : GMap GoString (LentE)} {d : GoString} {lay : WalLay}
    (e : M' !! d = M !! d) (h : TailZeros lay ∨ (M !! d ≠ none ∧ TailPend lay)) :
    TailZeros lay ∨ (M' !! d ≠ none ∧ TailPend lay) := by
  rw [e]; exact h

/-- The entries of the other directories when `dir`'s is absent from `M` and its layout changes. -/
private theorem lentOk_insert_of_none {T : GMap GoString GName} {Ls : GMap GoString WalLay}
    {dir : GoString} {lay' : WalLay} {M : GMap GoString (LentE)} (hM : M !! dir = none)
    {k : GoString} {x : LentE} (hk : M !! k = some x) (hx : LentOkT T Ls k x) :
    LentOkT T (<[dir := lay']> Ls) k x := by
  have e : k ≠ dir := by rintro rfl; rw [hM] at hk; cases hk
  obtain ⟨⟨hT, la, hla, hlen⟩, htg⟩ := hx
  exact ⟨⟨hT, la, by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hla, hlen⟩, LentTgt.insert_ne e htg⟩

private theorem zerosOk_insert {T : GMap GoString GName} {Ls : GMap GoString WalLay}
    {dir : GoString} {lay' : WalLay} {M : GMap GoString (LentE)} (hZ : ZerosOk T Ls M)
    (hz : TailZeros lay') : ZerosOk T (<[dir := lay']> Ls) M := by
  intro d la hT hla hp
  by_cases e : d = dir
  · subst e; rw [GMap.lookup_insert] at hla; cases hla; exact Or.inl hz
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla; exact hZ d la hT hla hp

/-- **The tail's layout replaced by its key's holder** (a cut, the window's fdatasync): any `old`,
F-Z. -/
theorem walLentRes_insert_key (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (lay' : WalLay) (hz : TailZeros lay') (hk : PreKeep Ls dir lay') :
    ⊢ walTailKey (W := W) dir γ -∗ walLentRes (W := W) T Ls tt -∗
      walTailKey (W := W) dir γ ∗ walLentRes (W := W) T (<[dir := lay']> Ls) tt := by
  iintro Hk HL
  icases walLentRes_notLent T Ls dir γ $$ Hk HL with ⟨%M, %hM, Hk, Ha, Htr, Hpr, Hm⟩
  iframe Hk
  unfold walLentRes
  iexists M
  iframe Ha
  isplitr
  · ipureintro; exact zerosOk_insert hM.2.1 hz
  isplitr
  · ipureintro; exact hM.2.2.insert (Or.inl hz)
  isplitl [Htr]
  · iapply walTornRes_same $$ Htr
  isplitl [Hpr]
  · iapply walPreRes_mono Ls _ (preMono_insert_nt (oldTgt_zeros hz) hk) $$ Hpr
  iapply BigSepM.bigSepM_mono (fun {k x} hk => ?_) $$ Hm
  iintro ⟨%hx, Hk⟩
  iframe Hk
  ipureintro
  exact lentOk_insert_of_none hM.1 hk hx

/-- **The tail's layout to be replaced by its key's holder**, the new layout (with F-Z) chosen later
(`walTailsRes_cut`). -/
theorem walLentRes_free (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) :
    ⊢ walTailKey (W := W) dir γ -∗ walLentRes (W := W) T Ls tt -∗
      walTailKey (W := W) dir γ ∗
        ∀ lay' : WalLay, ⌜TailZeros lay'⌝ -∗ ⌜PreKeep Ls dir lay'⌝ -∗
          walLentRes (W := W) T (<[dir := lay']> Ls) tt := by
  iintro Hk HL
  icases walLentRes_notLent T Ls dir γ $$ Hk HL with ⟨%M, %hM, Hk, Ha, Htr, Hpr, Hm⟩
  iframe Hk
  iintro %lay' %hz %hkp
  unfold walLentRes
  iexists M
  iframe Ha
  isplitr
  · ipureintro; exact zerosOk_insert hM.2.1 hz
  isplitr
  · ipureintro; exact hM.2.2.insert (Or.inl hz)
  isplitl [Htr]
  · iapply walTornRes_same $$ Htr
  isplitl [Hpr]
  · iapply walPreRes_mono Ls _ (preMono_insert_nt (oldTgt_zeros hz) hkp) $$ Hpr
  iapply BigSepM.bigSepM_mono (fun {k x} hk => ?_) $$ Hm
  iintro ⟨%hx, Hk⟩
  iframe Hk
  ipureintro
  exact lentOk_insert_of_none hM.1 hk hx

/-- **A tail registered** (`T` gains a directory it did not have), with F-Z. -/
theorem walLentRes_reg (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (hT : T !! dir = none) (hz : ∀ lay, Ls !! dir = some lay → TailZeros lay)
    (htt : ∀ k, k ≠ .clean → ¬ tt k dir) :
    walLentRes (W := W) T Ls tt ⊢ walLentRes (W := W) (<[dir := γ]> T) Ls tt := by
  unfold walLentRes
  iintro ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  iexists M
  iframe Ha
  isplitr
  · ipureintro
    intro d la hT' hla hp
    by_cases e : d = dir
    · subst e; exact Or.inl (hz la hla)
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hT'; exact HZ d la hT' hla hp
  isplitr
  · ipureintro; exact HI.reg
  isplitl [Htr]
  · iapply walTornRes_reg _ _ _ _ (fun S hr ht => hr.upd dir (fun d e => GMap.lookup_insert_ne _ _ (Ne.symm e)) (fun _ _ => rfl)
      (fun hh => ⟨fun hd => by obtain ⟨k, hk, h⟩ := ht dir hd; exact absurd h (htt k hk), hh.2⟩)) $$ Htr
  isplitl [Hpr]
  · iexact Hpr
  iapply BigSepM.bigSepM_mono (fun {k x} _ => ?_) $$ Hm
  iintro ⟨%hx, Hk⟩
  iframe Hk
  ipureintro
  obtain ⟨⟨hT', hl⟩, htg⟩ := hx
  have e : k ≠ dir := by rintro rfl; rw [hT] at hT'; cases hT'
  exact ⟨⟨by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hT', hl⟩, htg⟩

/-- **A tail registered, not yet zeroed** (I3b, `wal-tc15`; `ReadAll`'s registration): `T` gains
`dir`, the tail's key goes into the invariant and its holder gets the pending token, `|old|` its
layout's. No F-Z needed. -/
theorem walLentRes_regPend (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (lay : WalLay) (hT : T !! dir = none) (hl : Ls !! dir = some lay)
    (hr : TailZeros lay ∨ RepOld lay) :
    ⊢ walTailKey (W := W) dir γ -∗ walLentRes (W := W) T Ls tt ==∗
      walLentTokT (W := W) dir γ lay.old.length true lay.tgt ∗ walLentRes (W := W) (<[dir := γ]> T) Ls tt := by
  unfold walLentRes
  iintro Hk ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  cases hM : M !! dir with
  | some x =>
    ihave ⟨⟨%hx, -⟩, -⟩ := (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (x : LentE) =>
      iprop(⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)) hM).1 $$ Hm
    exfalso
    obtain ⟨⟨h1, -⟩, -⟩ := hx; rw [hT] at h1; cases h1
  | none =>
  -- the torn bit: whether `dir` is torn (design §31.2 item 3)
  unfold walTornRes
  icases Htr with ⟨%Tc, %Hc, %Cc, %S, HTa, %hTc⟩
  imod walLentTok_insert M dir γ lay.old.length true (decide (dir ∈ S)) lay.tgt hM $$ Ha with ⟨Ha, Hl⟩
  imodintro
  isplitl [Hl]
  · unfold walLentTokT; iexists _; iexact Hl
  iexists _
  iframe Ha
  isplitr
  · ipureintro
    intro d la hT' hla hp
    by_cases e : d = dir
    · subst e
      exact absurd (hp _ (GMap.lookup_insert _ _ _)) (by simp)
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hT'
      exact zerosOr_congr (GMap.lookup_insert_ne _ _ (Ne.symm e))
        (HZ d la hT' hla (fun x hx => hp x (by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hx)))
  isplitr
  · ipureintro; exact HI.reg
  have hT1 : (<[dir := γ]> T) !! dir = some γ := GMap.lookup_insert _ _ _
  have hT2 : ∀ k, k ≠ dir → (<[dir := γ]> T) !! k = T !! k := fun k e => GMap.lookup_insert_ne _ _ (Ne.symm e)
  generalize (<[dir := γ]> T) = T' at hT1 hT2 ⊢
  isplitl [HTa]
  · iexists Tc, Hc, Cc, S
    iframe HTa
    ipureintro
    refine ⟨hTc.1, hTc.2.1, ?_, hTc.2.2.2⟩
    refine hTc.2.2.1.upd dir (fun d e => hT2 d e) (fun d e => GMap.lookup_insert_ne _ _ (Ne.symm e)) ?_
    intro _
    refine ⟨fun hd => Or.inr ⟨_, _, _, by rw [GMap.lookup_insert, decide_eq_true hd]⟩, fun γ' k' t' h => ?_⟩
    rw [GMap.lookup_insert] at h
    simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq] at h
    exact h.2.2.2.1
  isplitl [Hpr]
  · iexact Hpr
  iapply (BigSepM.bigSepM_insert (Φ := fun (k : GoString) (x : LentE) =>
    iprop(⌜LentOkT T' Ls k x⌝ ∗ walTailKey (W := W) k x.1)) hM).2
  isplitl [Hk]
  · iframe Hk
    ipureintro; exact ⟨⟨hT1, lay, hl, rfl, fun _ => hr⟩, fun la hla => by rw [hl] at hla; cases hla; rfl⟩
  iapply BigSepM.bigSepM_mono (fun {k x} hk => ?_) $$ Hm
  iintro ⟨%hx, Hk⟩
  iframe Hk
  ipureintro
  obtain ⟨⟨hT', hl'⟩, htg⟩ := hx
  have e : k ≠ dir := by rintro rfl; rw [hT] at hT'; cases hT'
  exact ⟨⟨by rw [hT2 k e]; exact hT', hl'⟩, htg⟩

/-- **A tail removed by its key's holder** (`Close`). -/
theorem walLentRes_unreg (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) :
    ⊢ walTailKey (W := W) dir γ -∗ walLentRes (W := W) T Ls tt -∗
      walTailKey (W := W) dir γ ∗ walLentRes (W := W) (GMap.delete dir T) Ls tt := by
  iintro Hk HL
  icases walLentRes_notLent T Ls dir γ $$ Hk HL with ⟨%M, %hM, Hk, Ha, Htr, Hpr, Hm⟩
  iframe Hk
  unfold walLentRes
  iexists M
  iframe Ha
  isplitr
  · ipureintro
    intro d la hT hla hp
    by_cases e : d = dir
    · subst e; exact absurd (GMap.lookup_delete_eq _ _) hT
    · rw [GMap.lookup_delete_ne _ (Ne.symm e)] at hT; exact hM.2.1 d la hT hla hp
  isplitr
  · ipureintro
    intro d la hT hla
    by_cases e : d = dir
    · subst e
      by_cases hT0 : T !! d = none
      · exact hM.2.2 d la hT0 hla
      · exact Or.inl (hM.2.1.zeros hT0 hla hM.1)
    · rw [GMap.lookup_delete_ne _ (Ne.symm e)] at hT; exact hM.2.2 d la hT hla
  isplitl [Htr]
  · iapply walTornRes_reg _ _ _ _ (fun S hr _ => hr.upd dir (fun d e => GMap.lookup_delete_ne _ (Ne.symm e)) (fun _ _ => rfl)
      (fun hh => ⟨fun _ => Or.inl (GMap.lookup_delete _ _), hh.2⟩)) $$ Htr
  isplitl [Hpr]
  · iexact Hpr
  iapply BigSepM.bigSepM_mono (fun {k x} hk => ?_) $$ Hm
  iintro ⟨%hx, Hk⟩
  iframe Hk
  ipureintro
  have e : k ≠ dir := by
    change M !! k = some x at hk; rintro rfl; rw [hM.1] at hk; cases hk
  obtain ⟨⟨hT, hl⟩, htg⟩ := hx
  exact ⟨⟨by rw [GMap.lookup_delete_ne _ (Ne.symm e)]; exact hT, hl⟩, htg⟩

/-- **A lent tail's facts, its target named** (TORN): registered at its record's name, its `old` as long
as lent, its layout's target `t` (`LentTgt`); lent by the key's holder (`p = false`), F-Z or `TailPend`. -/
theorem walLentRes_lookupBT (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (k : Nat) (p b : Bool) (t : List WalEnc.WalRec) :
    ⊢ walLentTokBT (W := W) dir γ k p b t -∗ walLentRes (W := W) T Ls tt -∗
      ⌜LentOk T Ls dir (γ, k, p, false, []) ∧ LentTgt Ls dir t ∧
        (p = false → ∀ lay, Ls !! dir = some lay → TailZeros lay ∨ TailPend lay)⌝ ∗
        walLentTokBT (W := W) dir γ k p b t ∗ walLentRes (W := W) T Ls tt := by
  unfold walLentRes
  iintro Hl ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  icases walLentTok_lookup M dir γ k p b t $$ Ha Hl with %hM
  ihave ⟨⟨%hx, Hk⟩, Hm⟩ := (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (x : LentE) =>
    iprop(⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)) hM).1 $$ Hm
  iframe Hl
  isplitr
  · ipureintro
    refine ⟨hx.1.bit, hx.2, fun hp lay hl => ?_⟩
    rcases HZ dir lay (by rw [hx.1.1]; simp) hl (fun x' hx' => by rw [hM] at hx'; cases hx'; simpa using hp)
      with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h
  iexists M
  iframe Ha
  isplitr
  · ipureintro; exact HZ
  isplitr
  · ipureintro; exact HI
  isplitl [Htr]
  · iapply walTornRes_same $$ Htr
  isplitl [Hpr]
  · iexact Hpr
  iapply (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (x : LentE) =>
    iprop(⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)) hM).2
  iframe Hm Hk
  ipureintro; exact hx

/-- **A lent tail's facts**: registered at its record's name, its `old` as long as lent; lent by the
key's holder (`p = false`), F-Z. -/
theorem walLentRes_lookupB (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (k : Nat) (p b : Bool) :
    ⊢ walLentTokBB (W := W) dir γ k p b -∗ walLentRes (W := W) T Ls tt -∗
      ⌜LentOk T Ls dir (γ, k, p, false, []) ∧
        (p = false → ∀ lay, Ls !! dir = some lay → TailZeros lay ∨ TailPend lay)⌝ ∗
        walLentTokBB (W := W) dir γ k p b ∗ walLentRes (W := W) T Ls tt := by
  iintro Hl HL
  icases walLentTokBB_open $$ Hl with ⟨%t, Hl⟩
  icases walLentRes_lookupBT T Ls dir γ k p b t $$ Hl HL with ⟨%h, Hl, HL⟩
  ihave Hl := walLentTokBB_close (W := W) dir γ k p b t $$ Hl
  iframe Hl HL
  ipureintro; exact ⟨h.1, h.2.2⟩

/-- **A lent tail's facts, by its target-naming token** (`walLentRes_lookupBT`). -/
theorem walLentRes_lookupT (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (k : Nat) (p : Bool) (t : List WalEnc.WalRec) :
    ⊢ walLentTokT (W := W) dir γ k p t -∗ walLentRes (W := W) T Ls tt -∗
      ⌜LentOk T Ls dir (γ, k, p, false, []) ∧ LentTgt Ls dir t ∧
        (p = false → ∀ lay, Ls !! dir = some lay → TailZeros lay ∨ TailPend lay)⌝ ∗
        walLentTokT (W := W) dir γ k p t ∗ walLentRes (W := W) T Ls tt := by
  iintro Hl HL
  icases walLentTokT_open $$ Hl with ⟨%b, Hl⟩
  icases walLentRes_lookupBT T Ls dir γ k p b t $$ Hl HL with ⟨%h, Hl, HL⟩
  ihave Hl := walLentTokT_close (W := W) dir γ k p b t $$ Hl
  iframe Hl HL
  ipureintro; exact h

theorem walLentRes_lookup (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (k : Nat) (p : Bool) :
    ⊢ walLentTokB (W := W) dir γ k p -∗ walLentRes (W := W) T Ls tt -∗
      ⌜LentOk T Ls dir (γ, k, p, false, []) ∧
        (p = false → ∀ lay, Ls !! dir = some lay → TailZeros lay ∨ TailPend lay)⌝ ∗
        walLentTokB (W := W) dir γ k p ∗ walLentRes (W := W) T Ls tt := by
  iintro Hl HL
  icases walLentTokB_open $$ Hl with ⟨%b, %t, Hl⟩
  icases walLentRes_lookupBT T Ls dir γ k p b t $$ Hl HL with ⟨%h, Hl, HL⟩
  ihave Hl := walLentTokB_close (W := W) dir γ k p b t $$ Hl
  iframe Hl HL
  ipureintro; exact ⟨h.1, h.2.2⟩

/-- **A layout replaced under a lent token of kind `false`** (`walLentRes_insert_same` without `hr`: the
tail is lent, not registered, not yet zeroed, so `LentOk` asks nothing of `RepOld`), as a wand for the
layout chosen later (`walInvBody_tailW`'s continuation). -/
theorem walLentRes_insert_sameL (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (k : Nat) (t : List WalEnc.WalRec) (lay : WalLay) (hl : Ls !! dir = some lay) :
    ⊢ walLentTokT (W := W) dir γ k false t -∗ walLentRes (W := W) T Ls tt -∗
      walLentTokT (W := W) dir γ k false t ∗
        ∀ lay' : WalLay, ⌜lay'.old.length = lay.old.length ∧ (TailZeros lay → TailZeros lay') ∧
          (TailPend lay → TailZeros lay' ∨ TailPend lay') ∧ (T !! dir = none → TailZ0 lay → TailZ0 lay') ∧
          lay'.tgt = lay.tgt ∧ lay'.pre = lay.pre⌝ -∗
          walLentRes (W := W) T (<[dir := lay']> Ls) tt := by
  unfold walLentRes
  iintro Hl ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  icases walLentTokT_open $$ Hl with ⟨%b, Hl⟩
  icases walLentTok_lookup M dir γ k false b t $$ Ha Hl with %hM
  ihave Hl := walLentTokT_close (W := W) _ _ _ _ b t $$ Hl
  iframe Hl
  iintro %lay' %hp
  obtain ⟨ho, hz, hp, hz0, ht, hpre⟩ := hp
  iexists M
  iframe Ha
  isplitr
  · ipureintro
    intro d la' hT hla' hnp
    by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla'; cases hla'
      rcases HZ d lay hT hl hnp with h | ⟨h1, h⟩
      · exact Or.inl (hz h)
      · exact (hp h).elim Or.inl (fun h' => Or.inr ⟨h1, h'⟩)
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla'
      exact HZ d la' hT hla' hnp
  isplitr
  · ipureintro
    intro d la' hT hla'
    by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla'; cases hla'
      exact hz0 hT (HI d lay hT hl)
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla'
      exact HI d la' hT hla'
  isplitl [Htr]
  · iapply walTornRes_same $$ Htr
  isplitl [Hpr]
  · iapply walPreRes_mono Ls _ (preMono_insert_same hl hz ht hpre) $$ Hpr
  iapply BigSepM.bigSepM_mono (fun {d x} hd => ?_) $$ Hm
  iintro ⟨%hx, Hk⟩
  iframe Hk
  ipureintro
  obtain ⟨⟨hT, la, hla, hk, hkr⟩, htg⟩ := hx
  by_cases e : d = dir
  · subst e; rw [hl] at hla; cases hla
    change M !! d = some x at hd
    rw [hM] at hd; cases hd
    exact ⟨⟨hT, lay', GMap.lookup_insert _ _ _, by rw [ho, hk], fun h => by cases h⟩,
      LentTgt.insert_eq hl ht htg⟩
  · exact ⟨⟨hT, la, by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hla, hk, hkr⟩, LentTgt.insert_ne e htg⟩

/-- **A tail lent** by its key's holder: the key into the invariant, the token out, its `old` as long
as the layout's. -/
theorem walLentRes_lend (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (lay : WalLay) (hT : T !! dir = some γ) (hl : Ls !! dir = some lay) :
    ⊢ walTailKey (W := W) dir γ -∗ walLentRes (W := W) T Ls tt ==∗
      walLentTok (W := W) dir γ lay.old.length ∗ walLentRes (W := W) T Ls tt := by
  iintro Hk HL
  icases walLentRes_notLent T Ls dir γ $$ Hk HL with ⟨%M, %hM, Hk, Ha, Htr, Hpr, Hm⟩
  imod walLentTok_insert M dir γ lay.old.length false false lay.tgt hM.1 $$ Ha with ⟨Ha, Hl⟩
  imodintro
  ihave Hl := walLentTokB_close (W := W) _ _ _ _ false _ $$ Hl
  iframe Hl
  unfold walLentRes
  iexists _
  iframe Ha
  isplitr
  · ipureintro
    intro d la hT' hla hp
    by_cases e : d = dir
    · subst e
      exact Or.inl (hM.2.1.zeros hT' hla hM.1)
    · rcases hM.2.1 d la hT' hla (fun x hx => hp x (by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hx))
        with h | ⟨h1, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact h1, h⟩
  isplitr
  · ipureintro; exact hM.2.2
  isplitl [Htr]
  · iapply walTornRes_reg _ _ _ _ (fun S hr _ => hr.upd dir (fun _ _ => rfl) (fun d e => GMap.lookup_insert_ne _ _ (Ne.symm e))
      (fun hh => ⟨fun hd => (hh.1 hd).elim (fun h' => by rw [hT] at h'; cases h') (fun ⟨_, _, _, h'⟩ => by rw [hM.1] at h'; cases h'),
        fun _ _ _ h' => by rw [GMap.lookup_insert] at h'; simp at h'⟩)) $$ Htr
  isplitl [Hpr]
  · iexact Hpr
  iapply (BigSepM.bigSepM_insert (Φ := fun (dir : GoString) (x : LentE) =>
    iprop(⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)) hM.1).2
  iframe Hm Hk
  ipureintro; exact ⟨⟨hT, lay, hl, rfl, fun h => by cases h⟩, fun la hla => by rw [hl] at hla; cases hla; rfl⟩

/-- **A lent tail returned**: the token in, the key out, given F-Z of its layout (the key's holder
reads F-Z, `walLentRes_zeros`; `wal-tc17`: a lent tail may have `TailPend` instead). -/
theorem walLentRes_unlend (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (k : Nat) (hz : ∀ lay, Ls !! dir = some lay → TailZeros lay) :
    ⊢ walLentTok (W := W) dir γ k -∗ walLentRes (W := W) T Ls tt ==∗
      walTailKey (W := W) dir γ ∗ walLentRes (W := W) T Ls tt := by
  unfold walLentRes
  iintro Hl ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  icases walLentTokB_open $$ Hl with ⟨%b, %t, Hl⟩
  icases walLentTok_lookup M dir γ k false b t $$ Ha Hl with %hM
  ihave ⟨⟨-, Hk⟩, Hm⟩ := (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (x : LentE) =>
    iprop(⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)) hM).1 $$ Hm
  imod walLentTok_delete M dir γ k false b t $$ Ha Hl with Ha
  imodintro
  iframe Hk
  iexists _
  iframe Ha Hm
  isplitr
  · ipureintro
    intro d la hT hla hp
    by_cases e : d = dir
    · subst e; exact Or.inl (hz la hla)
    · exact zerosOr_congr (GMap.lookup_delete_ne _ (Ne.symm e))
        (HZ d la hT hla (fun x hx => hp x (by rw [GMap.lookup_delete_ne _ (Ne.symm e)]; exact hx)))
  isplitr
  · ipureintro; exact HI
  iframe Hpr
  iapply walTornRes_reg _ _ _ _ (fun S hr _ => hr.upd dir (fun _ _ => rfl) (fun d e => GMap.lookup_delete_ne _ (Ne.symm e))
      (fun hh => ⟨fun hd => Or.inl ((hh.1 hd).resolve_right (fun ⟨_, _, _, h'⟩ => by rw [hM] at h'; simp at h')),
        fun _ _ _ h' => by rw [GMap.lookup_delete_eq] at h'; cases h'⟩)) $$ Htr

/-- **A lent tail zeroed** (I3b, `wal-tc15`; the fdatasync after `ZeroToEnd`): the token of either
kind (`wal-tc17`: a pending tail's, or one `walLentRes_pendStop` made) in, the key out, the tail's
layout replaced by one with F-Z. -/
theorem walLentRes_unpend (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (k : Nat) (p : Bool) (htt : p = true → ∀ k, k ≠ .clean → ¬ tt k dir) :
    ⊢ walLentTokB (W := W) dir γ k p -∗ walLentRes (W := W) T Ls tt ==∗
      walTailKey (W := W) dir γ ∗
        ∀ lay' : WalLay, ⌜TailZeros lay'⌝ -∗ ⌜PreKeep Ls dir lay'⌝ -∗
          walLentRes (W := W) T (<[dir := lay']> Ls) tt := by
  unfold walLentRes
  iintro Hl ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  icases walLentTokB_open $$ Hl with ⟨%b, %t, Hl⟩
  icases walLentTok_lookup M dir γ k p b t $$ Ha Hl with %hM
  ihave ⟨⟨-, Hk⟩, Hm⟩ := (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (x : LentE) =>
    iprop(⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)) hM).1 $$ Hm
  imod walLentTok_delete M dir γ k p b t $$ Ha Hl with Ha
  imodintro
  iframe Hk
  iintro %lay' %hz %hkp
  iexists _
  iframe Ha
  isplitr
  · ipureintro
    intro d la hT hla hp
    by_cases e : d = dir
    · subst e; rw [GMap.lookup_insert] at hla; cases hla; exact Or.inl hz
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hla
      exact zerosOr_congr (GMap.lookup_delete_ne _ (Ne.symm e))
        (HZ d la hT hla (fun x hx => hp x (by rw [GMap.lookup_delete_ne _ (Ne.symm e)]; exact hx)))
  isplitr
  · ipureintro; exact HI.insert (Or.inl hz)
  isplitl [Htr]
  · iapply walTornRes_reg _ _ _ _ (fun S hr ht => hr.upd dir (fun _ _ => rfl) (fun d e => GMap.lookup_delete_ne _ (Ne.symm e))
      (fun hh => ⟨fun hd => Or.inl ((hh.1 hd).resolve_right (fun ⟨_, _, _, h'⟩ => by
        cases p
        · rw [hM] at h'; simp at h'
        · obtain ⟨k, hk, h⟩ := ht dir hd; exact absurd h (htt rfl k hk))), fun _ _ _ h' => by rw [GMap.lookup_delete_eq] at h'; cases h'⟩)) $$ Htr
  isplitl [Hpr]
  · iapply walPreRes_mono Ls _ (preMono_insert_nt (oldTgt_zeros hz) hkp) $$ Hpr
  iapply BigSepM.bigSepM_mono (fun {k' x} hk => ?_) $$ Hm
  iintro ⟨%hx, Hk⟩
  iframe Hk
  ipureintro
  have e : k' ≠ dir := by
    change GMap.delete dir M !! k' = some x at hk; rintro rfl; rw [GMap.lookup_delete_eq] at hk; cases hk
  obtain ⟨⟨hT, la, hla, hlen⟩, htg⟩ := hx
  exact ⟨⟨hT, la, by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hla, hlen⟩, LentTgt.insert_ne e htg⟩

/-- **A pending tail whose reader stopped at `wr`** (I3b, `wal-tc17`, finding B; `ZeroToEnd`'s first
step): the pending token in, the lent token (kind `false`) out, given `TailPend` of its layout (the
zero length word at `wr`, which the handle's bytes show). The resize supplies then step the tail by
`crashOkA_tailPend`. -/
theorem walLentRes_pendStop (T : GMap GoString GName) (Ls : GMap GoString WalLay) (dir : GoString)
    (γ : GName) (k : Nat) (hp : ∀ lay, Ls !! dir = some lay → TailPend lay) (htt : ∀ k, k ≠ .clean → ¬ tt k dir) :
    ⊢ walPendTok (W := W) dir γ k -∗ walLentRes (W := W) T Ls tt ==∗
      walLentTok (W := W) dir γ k ∗ walLentRes (W := W) T Ls tt := by
  unfold walLentRes
  iintro Hl ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  icases walLentTokB_open $$ Hl with ⟨%b, %t, Hl⟩
  icases walLentTok_lookup M dir γ k true b t $$ Ha Hl with %hM
  ihave ⟨⟨%hx, Hk⟩, Hm⟩ := (BigSepM.bigSepM_delete (Φ := fun (dir : GoString) (x : LentE) =>
    iprop(⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)) hM).1 $$ Hm
  imod walLentTok_delete M dir γ k true b t $$ Ha Hl with Ha
  have hM0 : (GMap.delete dir M) !! dir = none := GMap.lookup_delete_eq _ _
  imod walLentTok_insert (GMap.delete dir M) dir γ k false b t hM0 $$ Ha with ⟨Ha, Hl⟩
  imodintro
  ihave Hl := walLentTokB_close (W := W) _ _ _ _ b t $$ Hl
  iframe Hl
  iexists _
  iframe Ha
  isplitr
  · ipureintro
    intro d la hT hla hnp
    by_cases e : d = dir
    · subst e
      exact Or.inr ⟨by rw [GMap.lookup_insert]; simp, hp la hla⟩
    · have e1 : (<[dir := (γ, k, false, b, t)]> (GMap.delete dir M)) !! d = M !! d := by
        rw [GMap.lookup_insert_ne _ _ (Ne.symm e), GMap.lookup_delete_ne _ (Ne.symm e)]
      exact zerosOr_congr e1 (HZ d la hT hla (fun x hx => hnp x (by rw [e1]; exact hx)))
  isplitr
  · ipureintro; exact HI
  isplitl [Htr]
  · iapply walTornRes_reg _ _ _ _ (fun S hr ht => hr.upd dir (fun _ _ => rfl)
      (fun d e => by rw [GMap.lookup_insert_ne _ _ (Ne.symm e), GMap.lookup_delete_ne _ (Ne.symm e)])
      (fun _ => ⟨fun hd => by obtain ⟨k, hk, h⟩ := ht dir hd; exact absurd h (htt k hk),
        fun _ _ _ h' => by rw [GMap.lookup_insert] at h'; simp at h'⟩)) $$ Htr
  isplitl [Hpr]
  · iexact Hpr
  iapply (BigSepM.bigSepM_insert (Φ := fun (dir : GoString) (x : LentE) =>
    iprop(⌜LentOkT T Ls dir x⌝ ∗ walTailKey (W := W) dir x.1)) hM0).2
  iframe Hm Hk
  ipureintro; exact ⟨hx.1.kindFalse, hx.2⟩

/-- **The unregistered tails' `TailZ0`** (`walLentRes`'s `IdleZ0`). -/
theorem walLentRes_idle (T : GMap GoString GName) (Ls : GMap GoString WalLay) :
    walLentRes (W := W) T Ls tt ⊢ ⌜IdleZ0 T Ls⌝ ∗ walLentRes (W := W) T Ls tt := by
  unfold walLentRes
  iintro ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  isplitr
  · ipureintro; exact HI
  iexists M
  iframe Ha Htr Hpr Hm
  ipureintro; exact ⟨HZ, HI⟩

/-- **The torn directories' predicate replaced by a weaker one** (`tt` implies `tt'`). -/
theorem walLentRes_tt (tt' : TornTag → GoString → Prop) (h : ∀ k, k ≠ .clean → ∀ d, tt k d → tt' k d)
    (hc : ∀ d, tt .clean d → tt' .clean d := by intro d h; exact h) :
    walLentRes (W := W) T Ls tt ⊢ walLentRes (W := W) T Ls tt' := by
  unfold walLentRes
  iintro ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  iexists M
  iframe Ha Hm
  isplitr
  · ipureintro; exact HZ
  isplitr
  · ipureintro; exact HI
  iframe Hpr
  iapply walTornRes_change _ _ _ _ tt' (fun S hr _ => ⟨hr, fun k hk d _ h' => h k hk d h'⟩) hc $$ Htr

/-- **The torn directories' predicate changed at a registered directory whose key is held** (key holders:
every write, `cut`, syncs, `Close`, purge): the directory is not torn (`TornReg`). -/
theorem walLentRes_tt_key (dir : GoString) (γ : GName) (hT : T !! dir ≠ none) (tt' : TornTag → GoString → Prop)
    (h : ∀ k, k ≠ .clean → ∀ d, d ≠ dir → tt k d → tt' k d) (hc : ∀ d, tt .clean d → tt' .clean d := by intro d h; exact h) :
    ⊢ walTailKey (W := W) dir γ -∗ walLentRes (W := W) T Ls tt -∗
      walTailKey (W := W) dir γ ∗ walLentRes (W := W) T Ls tt' := by
  iintro Hk HL
  icases walLentRes_notLent T Ls dir γ $$ Hk HL with ⟨%M, %hM, Hk, Ha, Htr, Hpr, Hm⟩
  iframe Hk
  unfold walLentRes
  iexists M
  iframe Ha Hm
  isplitr
  · ipureintro; exact hM.2.1
  isplitr
  · ipureintro; exact hM.2.2
  iframe Hpr
  iapply walTornRes_change _ _ _ _ tt' (fun S hr _ => ⟨hr, fun k hk d hd h' => by
    by_cases e : d = dir
    · subst e
      rcases (hr d).1 hd with h' | ⟨_, _, _, h'⟩
      · exact absurd h' hT
      · rw [hM.1] at h'; cases h'
    · exact h k hk d e h'⟩) hc $$ Htr

/-- **The torn directories' predicate changed at a registered directory lent with kind `false`, the token's
target named** (TORN; `walLentRes_tt_lent`): the directory is not torn (`TornReg`). -/
theorem walLentRes_tt_lentT (dir : GoString) (γ : GName) (k : Nat) (t : List WalEnc.WalRec) (hT : T !! dir ≠ none)
    (tt' : TornTag → GoString → Prop) (h : ∀ k, k ≠ .clean → ∀ d, d ≠ dir → tt k d → tt' k d)
    (hc : ∀ d, tt .clean d → tt' .clean d := by intro d h; exact h) :
    ⊢ walLentTokT (W := W) dir γ k false t -∗ walLentRes (W := W) T Ls tt -∗
      walLentTokT (W := W) dir γ k false t ∗ walLentRes (W := W) T Ls tt' := by
  unfold walLentRes
  iintro Hl ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  icases walLentTokT_open $$ Hl with ⟨%b, Hl⟩
  icases walLentTok_lookup M dir γ k false b t $$ Ha Hl with %hM
  ihave Hl := walLentTokT_close (W := W) _ _ _ _ b t $$ Hl
  iframe Hl
  iexists M
  iframe Ha Hm
  isplitr
  · ipureintro; exact HZ
  isplitr
  · ipureintro; exact HI
  iframe Hpr
  iapply walTornRes_change _ _ _ _ tt' (fun S hr _ => ⟨hr, fun k hk d hd h' => by
    by_cases e : d = dir
    · subst e
      rcases (hr d).1 hd with h' | ⟨_, _, _, h'⟩
      · exact absurd h' hT
      · rw [hM] at h'; simp at h'
    · exact h k hk d e h'⟩) hc $$ Htr

/-- **The torn directories' predicate changed at a registered directory lent with kind `false`** (the
window's steps): the directory is not torn (`TornReg`). -/
theorem walLentRes_tt_lent (dir : GoString) (γ : GName) (k : Nat) (hT : T !! dir ≠ none)
    (tt' : TornTag → GoString → Prop) (h : ∀ k, k ≠ .clean → ∀ d, d ≠ dir → tt k d → tt' k d)
    (hc : ∀ d, tt .clean d → tt' .clean d := by intro d h; exact h) :
    ⊢ walLentTokB (W := W) dir γ k false -∗ walLentRes (W := W) T Ls tt -∗
      walLentTokB (W := W) dir γ k false ∗ walLentRes (W := W) T Ls tt' := by
  iintro Hl HL
  icases walLentTokB_openT $$ Hl with ⟨%t, Hl⟩
  icases walLentRes_tt_lentT dir γ k t hT tt' h hc $$ Hl HL with ⟨Hl, HL⟩
  ihave Hl := walLentTokT_forget (W := W) _ _ _ _ _ $$ Hl
  iframe Hl HL

/-- **The torn directories' predicate changed at a registered directory lent with kind `true`, by its raw
token** (`Repair`'s truncate, `walInvBody_tailW`): the directory is torn only if the bit `b` is set
(`TornReg`; design §34.2 item 2) or a hard stop (F12 (D1), design C: the bit marks a bad directory; `hd` at a hard
stop is the "not hard" obligation, refuted by the caller). -/
theorem walLentRes_tt_lentB (dir : GoString) (γ : GName) (k : Nat) (b : Bool) (t : List WalEnc.WalRec) (hT : T !! dir ≠ none)
    (tt' : TornTag → GoString → Prop) (h : ∀ k, k ≠ .clean → ∀ d, d ≠ dir → tt k d → tt' k d)
    (hd : b = true → ∀ k, k ≠ .clean → tt k dir → tt' k dir)
    (hc : ∀ d, tt .clean d → tt' .clean d := by intro d h; exact h) :
    ⊢ walLentTokBT (W := W) dir γ k true b t -∗ walLentRes (W := W) T Ls tt -∗
      walLentTokBT (W := W) dir γ k true b t ∗ walLentRes (W := W) T Ls tt' := by
  unfold walLentRes
  iintro Hl ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  icases walLentTok_lookup M dir γ k true b t $$ Ha Hl with %hM
  iframe Hl
  iexists M
  iframe Ha Hm
  isplitr
  · ipureintro; exact HZ
  isplitr
  · ipureintro; exact HI
  iframe Hpr
  iapply walTornRes_change _ _ _ _ tt' (fun S hr _ => ⟨hr, fun k hk d hd' h' => by
    by_cases e : d = dir
    · subst e
      rcases (hr d).1 hd' with h' | ⟨_, _, _, h''⟩
      · exact absurd h' hT
      · rw [hM] at h''; cases h''; exact hd rfl k hk h'
    · exact h k hk d e h'⟩) hc $$ Htr

/-- **The open handles' tails** (W6): the invariant's half of the tails' authority, a change in
flight only on a registered tail (`TailsOnly`), and for each directory with an open handle, its WAL
and layout, the last segment, F-Z, the record boundary (`TailBound`), and the invariant's half of the
tail; every other WAL idle (`WalTailIdle`); the lent tails (`walLentRes`). -/
def walTailsRes (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) : IProp GF :=
  letI := walAllG (W := W)
  iprop(∃ T : GMap GoString GName, walTailsAuth (W := W) T ∗ ⌜TailsOnly T Ls F⌝ ∗
    ⌜WalTailIdle C Mr s Ls T⌝ ∗
    ([∗map] dir ↦ γ ∈ T, ∃ (d : WalDur) (lay : WalLay) (g : SegG),
      ⌜s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ lay.segs.getLast? = some g ∧ TailZ0 lay ∧
        TailBound C Mr d lay⌝ ∗
      ghostVar γ (1 : Qp).half (tailG d lay g.ino (F !! g.ino))) ∗
      walLentRes (W := W) T Ls (tornClean C Mr s Ls))

instance walTailsRes_timeless (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState)
    (Ls : GMap GoString WalLay) (F : GMap Ino SegFl) :
    Timeless (walTailsRes (W := W) C Mr s Ls F) := by
  unfold walTailsRes
  letI := walAllG (W := W)
  haveI : ∀ (γ : GName) (x : TailG), Timeless (ghostVar (GF := GF) γ (1 : Qp).half x) :=
    fun _ _ => inferInstance
  haveI : ∀ (dir : GoString) (γ : GName), Timeless (iprop(∃ (d : WalDur) (lay : WalLay) (g : SegG),
      ⌜s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ lay.segs.getLast? = some g ∧ TailZ0 lay ∧
        TailBound C Mr d lay⌝ ∗
      ghostVar (GF := GF) γ (1 : Qp).half (tailG d lay g.ino (F !! g.ino)))) :=
      fun _ _ => inferInstance
  infer_instance

/-- **The lent tails across a bump of the incarnations** (`walTornRes_bump`). -/
theorem walLentRes_bump (T : GMap GoString GName) (Ls : GMap GoString WalLay) (hT : T = ∅) :
    walLentRes (W := W) T Ls tt ⊢ ∃ I : GMap GoString Nat, walIncS (W := W) I ∗
      ∀ I' : GMap GoString Nat, ⌜∀ d, incOf I d ≤ incOf I' d⌝ -∗ walIncS (W := W) I' -∗
        walLentRes (W := W) T Ls (fun b d => incOf I' d = incOf I d ∧ tt b d) := by
  unfold walLentRes
  iintro ⟨%M, Ha, %HZ, %HI, Htr, Hpr, Hm⟩
  -- no tail registered (`hT`), so none lent: `TornReg`'s second half survives the bump
  by_cases he : ∃ d γ k t, M !! d = some (γ, k, true, true, t)
  · obtain ⟨d, γ, k, t, hd⟩ := he
    ihave H := BigSepM.bigSepM_lookup (show Iris.Std.PartialMap.get? M d = some (γ, k, true, true, t) from hd) $$ Hm
    icases H with ⟨%hL, -⟩
    have h1 := hL.1.1
    subst hT; rw [GMap.lookup_empty] at h1; cases h1
  icases walTornRes_bump T M (fun d γ k t h => he ⟨d, γ, k, t, h⟩) $$ Htr with ⟨%I, HIs, Htr⟩
  iexists I
  iframe HIs
  iintro %I' %hI HI'
  iexists M
  iframe Ha Hm
  isplitr
  · ipureintro; exact HZ
  isplitr
  · ipureintro; exact HI
  iframe Hpr
  iapply Htr $$ %I' %hI HI'

/-- **`ValidSnapshotEntries`' insertion** (W1 Type bytes, design §15.3, §31.2 item 7): with the lock held (the
program's half of the tails empty, so no tail registered) and `dir`'s tail idle, `dir`'s layout is not torn, or
`dir` joins the torn directories at the incarnation of a share `I` (`walTornRes_insert`; `tornIn` from
`TailTorn` and the exact tail's `TornHandle`, `tornHandle_of_idle`). -/
theorem walTailsRes_tornIns (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (d : WalDur) (lay : WalLay) {ents : Ents} (I : GMap GoString Nat)
    (hd : s.wal !! dir = some d) (hl : Ls !! dir = some lay) (habs : WalAbsD C Mr d lay ents)
    (hi : TailIdle C Mr d lay) :
    ⊢ walTailsRes (W := W) C Mr s Ls F -∗ walTailsFrag (W := W) ∅ -∗ walIncQ (W := W) I ==∗
      walTailsRes (W := W) C Mr s Ls F ∗ walTailsFrag (W := W) ∅ ∗ walIncQ (W := W) I ∗
        (⌜¬ TailTorn C Mr d lay⌝ ∨ walTornI (W := W) dir (incOf I dir)) := by
  by_cases ht : TailTorn C Mr d lay
  · unfold walTailsRes walLentRes
    iintro ⟨%T, Ha, %Ho, %Hi, Hm, %M, HLa, %HZ, %HZ0, Htr, Hpr, Hbig⟩ Htf HI
    icases walTails_agree (W := W) T ∅ $$ Ha Htf with %hT
    subst hT
    imod walTornRes_insert (tt := tornClean C Mr s Ls) ∅ M dir I (GMap.lookup_empty _)
      ⟨d, lay, hd, hl, ht, tornHandle_of_idle habs hi ht⟩ (fun hc htn => not_tornIn_of_clean hc htn) (fun hh htn => not_hardIn_of_tornIn htn hh)
      $$ Htr HI with ⟨Htr, Ht, HI⟩
    imodintro
    iframe Htf HI
    isplitl [Ha Hm HLa Htr Hpr Hbig]
    · iexists ∅
      iframe Ha Hm
      isplitr
      · ipureintro; exact Ho
      isplitr
      · ipureintro; exact Hi
      iexists M
      iframe HLa Htr Hpr Hbig
      ipureintro; exact ⟨HZ, HZ0⟩
    · iright; iexact Ht
  · iintro Htl Htf HI
    imodintro
    iframe Htl Htf HI
    ileft; ipureintro; exact ht

/-- **`Unsaved`'s hard-stop insertion** (F12 (D1); `walTailsRes_tornIns`' twin, `walTornRes_insertHard`): with the
lock held and `dir`'s tail idle, `dir`'s layout is not hard (or torn), or `dir` joins the hard directories at the
incarnation of a share `I` (`hardIn` from `TailHard`, `¬ TailTorn` and the exact tail's `HardHandle`,
`hardHandle_of_idle`). -/
theorem walTailsRes_hardIns (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (d : WalDur) (lay : WalLay) {ents : Ents} (I : GMap GoString Nat)
    (hd : s.wal !! dir = some d) (hl : Ls !! dir = some lay) (habs : WalAbsD C Mr d lay ents)
    (hi : TailIdle C Mr d lay) :
    ⊢ walTailsRes (W := W) C Mr s Ls F -∗ walTailsFrag (W := W) ∅ -∗ walIncQ (W := W) I ==∗
      walTailsRes (W := W) C Mr s Ls F ∗ walTailsFrag (W := W) ∅ ∗ walIncQ (W := W) I ∗
        (⌜¬ TailHard C Mr d lay ∨ TailTorn C Mr d lay⌝ ∨ walDecStopI (W := W) dir (incOf I dir)) := by
  by_cases hh : TailHard C Mr d lay ∧ ¬ TailTorn C Mr d lay
  · unfold walTailsRes walLentRes
    iintro ⟨%T, Ha, %Ho, %Hi, Hm, %M, HLa, %HZ, %HZ0, Htr, Hpr, Hbig⟩ Htf HI
    icases walTails_agree (W := W) T ∅ $$ Ha Htf with %hT
    subst hT
    imod walTornRes_insertHard (tt := tornClean C Mr s Ls) ∅ M dir I (GMap.lookup_empty _)
      ⟨d, lay, hd, hl, hh.1, hh.2, hardHandle_of_idle habs hi hh.1 hh.2⟩
      (fun hc hhd => by
        obtain ⟨la, hla, hz⟩ := hc
        exact not_hardIn_of_zeros (fun lay' hl' => by rw [hla] at hl'; cases hl'; exact hz) hhd)
      (fun htn hhd => not_hardIn_of_tornIn htn hhd)
      $$ Htr HI with ⟨Htr, Ht, HI⟩
    imodintro
    iframe Htf HI
    isplitl [Ha Hm HLa Htr Hpr Hbig]
    · iexists ∅
      iframe Ha Hm
      isplitr
      · ipureintro; exact Ho
      isplitr
      · ipureintro; exact Hi
      iexists M
      iframe HLa Htr Hpr Hbig
      ipureintro; exact ⟨HZ, HZ0⟩
    · iright; iexact Ht
  · iintro Htl Htf HI
    imodintro
    iframe Htl Htf HI
    ileft; ipureintro
    by_cases h1 : TailHard C Mr d lay
    · exact .inr (Classical.byContradiction fun h2 => hh ⟨h1, h2⟩)
    · exact .inl h1

/-- **A torn incarnation, current by a quarter of the incarnations, is torn in the invariant**
(`walTornAuth_lookup`, `TornOk`: W1 Type bytes, `ReadAll`'s look). -/
theorem walTailsRes_tornLook (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (I : GMap GoString Nat) :
    ⊢ walTailsRes (W := W) C Mr s Ls F -∗ walTornI (W := W) dir (incOf I dir) -∗ walIncQ (W := W) I -∗
      ⌜tornIn C Mr s Ls dir⌝ ∗ walTailsRes (W := W) C Mr s Ls F ∗ walIncQ (W := W) I := by
  unfold walTailsRes walLentRes walTornRes
  iintro ⟨%T, Ha, %Ho, %Hi, Hm, %M, HLa, %HZ, %HZ0, ⟨%Tc, %Hc, %Cc, %S, Htc, %htc⟩, Hpr, Hbig⟩ #Ht HI
  icases walTornAuth_lookup Tc Hc Cc dir I $$ Htc Ht HI with ⟨%hm, Htc, HI⟩
  iframe HI
  isplitr
  · ipureintro; exact htc.2.1 dir hm
  iexists T
  iframe Ha Hm
  isplitr
  · ipureintro; exact Ho
  isplitr
  · ipureintro; exact Hi
  iexists M
  iframe HLa Hpr Hbig
  isplitr
  · ipureintro; exact HZ
  isplitr
  · ipureintro; exact HZ0
  iexists Tc, Hc, Cc, S
  iframe Htc
  ipureintro; exact htc

/-- **A clean incarnation, current by a quarter of the incarnations, has a zeroed layout** (`hNT`;
`walTornAuth_cleanLookup`). -/
theorem walTailsRes_cleanLook (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (I : GMap GoString Nat) :
    ⊢ walTailsRes (W := W) C Mr s Ls F -∗ walCleanI (W := W) dir (incOf I dir) -∗ walIncQ (W := W) I -∗
      ⌜cleanZ Ls dir⌝ ∗ walTailsRes (W := W) C Mr s Ls F ∗ walIncQ (W := W) I := by
  unfold walTailsRes walLentRes walTornRes
  iintro ⟨%T, Ha, %Ho, %Hi, Hm, %M, HLa, %HZ, %HZ0, ⟨%Tc, %Hc, %Cc, %S, Htc, %htc⟩, Hpr, Hbig⟩ #Ht HI
  icases walTornAuth_cleanLookup Tc Hc Cc dir I $$ Htc Ht HI with ⟨%hm, Htc, HI⟩
  iframe HI
  isplitr
  · ipureintro; exact htc.2.2.2.1 dir hm
  iexists T
  iframe Ha Hm
  isplitr
  · ipureintro; exact Ho
  isplitr
  · ipureintro; exact Hi
  iexists M
  iframe HLa Hpr Hbig
  isplitr
  · ipureintro; exact HZ
  isplitr
  · ipureintro; exact HZ0
  iexists Tc, Hc, Cc, S
  iframe Htc
  ipureintro; exact htc

/-- **A zeroed layout's current incarnation recorded clean** (`hNT`, WT-1's route (1); `walTornRes_mint`): its F-Z
refutes `tornIn`. -/
theorem walTailsRes_mintClean (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (I : GMap GoString Nat) (hc : cleanZ Ls dir) :
    ⊢ walTailsRes (W := W) C Mr s Ls F -∗ walIncQ (W := W) I ==∗
      walTailsRes (W := W) C Mr s Ls F ∗ walCleanI (W := W) dir (incOf I dir) ∗ walIncQ (W := W) I := by
  unfold walTailsRes walLentRes
  iintro ⟨%T, Ha, %Ho, %Hi, Hm, %M, HLa, %HZ, %HZ0, Htr, Hpr, Hbig⟩ HI
  imod walTornRes_mint (tt := tornClean C Mr s Ls) T M dir I hc (not_bad_of_clean hc) $$ Htr HI
    with ⟨Htr, Ht, HI⟩
  imodintro
  iframe Ht HI
  iexists T
  iframe Ha Hm
  isplitr
  · ipureintro; exact Ho
  isplitr
  · ipureintro; exact Hi
  iexists M
  iframe HLa Htr Hpr Hbig
  ipureintro; exact ⟨HZ, HZ0⟩

/-- (TORN step 3) **The pre-crash history of a WAL** (`ValidSnapshotEntries`' torn disjunct): its element
(`walPreH`, added with `lay.pre` if `dir` has none), the layout's `pre` while its old tail has a target. -/
theorem walTailsRes_preGet (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (lay : WalLay) (hl : Ls !! dir = some lay) :
    ⊢ walTailsRes (W := W) C Mr s Ls F ==∗
      walTailsRes (W := W) C Mr s Ls F ∗ ∃ H0, walPreH (W := W) dir H0 ∗ ⌜oldTgt lay ≠ [] → H0 = lay.pre⌝ := by
  unfold walTailsRes walLentRes walPreRes
  iintro ⟨%T, Ha, %Ho, %Hi, Hm, %M, HLa, %HZ, %HZ0, Htr, ⟨⟨%P, Hpa, %hP⟩, Hpz⟩, Hbig⟩
  imod walPreAuth_get P dir lay.pre $$ Hpa with ⟨%P', %H1, Hpa, #Hh, %hP'⟩
  imodintro
  isplitl [Ha Hm HLa Htr Hpa Hpz Hbig]
  · iexists T
    iframe Ha Hm
    isplitr
    · ipureintro; exact Ho
    isplitr
    · ipureintro; exact Hi
    iexists M
    iframe HLa Htr Hbig Hpz
    isplitr
    · ipureintro; exact HZ
    isplitr
    · ipureintro; exact HZ0
    iexists P'
    iframe Hpa
    ipureintro
    intro d la hla
    refine ⟨fun ht => hP'.1 d la.pre (hP.tgt hla ht), ?_⟩
    rcases (hP d la hla).2 with h | h
    · exact Or.inl h
    · exact Or.inr (hP'.1 d la.pre h)
  iexists H1
  iframe Hh
  ipureintro
  intro ht
  have e := hP.tgt hl ht
  rcases hP'.2 with h | ⟨h, -⟩
  · rw [e] at h; cases h; rfl
  · rw [e] at h; cases h

/-- (I-W, option (A), WAL lead 39) **`walPreZ` of a directory whose layout has `pre = []`** (`Create`'s, after its
commit): `dir` joins `walPreZ`'s authority, and `PreZ` stays (`PreKeep` keeps it afterwards). -/
theorem walTailsRes_preZAdd (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (hl : ∀ lay, Ls !! dir = some lay → lay.pre = []) :
    ⊢ walTailsRes (W := W) C Mr s Ls F ==∗ walTailsRes (W := W) C Mr s Ls F ∗ walPreZ (W := W) dir := by
  unfold walTailsRes walLentRes walPreRes
  iintro ⟨%T, Ha, %Ho, %Hi, Hm, %M, HLa, %HZ, %HZ0, Htr, ⟨Hpa, %Z, Hz, %hZ⟩, Hbig⟩
  imod walPreZ_add Z dir (fun h hh => (hZ dir h hh).1) $$ Hz with ⟨%Z', Hz, #Hd, %hZ'⟩
  imodintro
  iframe Hd
  iexists T
  iframe Ha Hm
  isplitr
  · ipureintro; exact Ho
  isplitr
  · ipureintro; exact Hi
  iexists M
  iframe HLa Htr Hbig Hpa
  isplitr
  · ipureintro; exact HZ
  isplitr
  · ipureintro; exact HZ0
  iexists Z'
  iframe Hz
  ipureintro
  intro d x hx
  rcases hZ' d x hx with h | ⟨rfl, rfl⟩
  · exact hZ d x h
  · exact ⟨rfl, hl⟩

/-- `walTailsRes_tornLook` under a disjunction: `P`, or `dir` torn in the invariant. -/
theorem walTailsRes_tornOr (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (I : GMap GoString Nat) (P : Prop) :
    ⊢ walTailsRes (W := W) C Mr s Ls F -∗ (⌜P⌝ ∨ walTornI (W := W) dir (incOf I dir)) -∗ walIncQ (W := W) I -∗
      ⌜P ∨ tornIn C Mr s Ls dir⌝ ∗ walTailsRes (W := W) C Mr s Ls F ∗ walIncQ (W := W) I := by
  iintro Htl Hz HI
  icases Hz with (%h | #Ht)
  · iframe Htl HI; ipureintro; exact Or.inl h
  · icases walTailsRes_tornLook C Mr s Ls F dir I $$ Htl Ht HI with ⟨%h, Htl, HI⟩
    iframe Htl HI; ipureintro; exact Or.inr h

/-- **A hard stop, current by a quarter of the incarnations, is a hard stop in the invariant**
(`walTornAuth_hardLookup`; F12 (D1), `ReadAll`'s look with `hard`: `walTailsRes_tornLook`'s twin). -/
theorem walTailsRes_hardLook (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (I : GMap GoString Nat) :
    ⊢ walTailsRes (W := W) C Mr s Ls F -∗ walDecStopI (W := W) dir (incOf I dir) -∗ walIncQ (W := W) I -∗
      ⌜hardIn C Mr s Ls dir⌝ ∗ walTailsRes (W := W) C Mr s Ls F ∗ walIncQ (W := W) I := by
  unfold walTailsRes walLentRes walTornRes
  iintro ⟨%T, Ha, %Ho, %Hi, Hm, %M, HLa, %HZ, %HZ0, ⟨%Tc, %Hc, %Cc, %S, Htc, %htc⟩, Hpr, Hbig⟩ #Ht HI
  icases walTornAuth_hardLookup Tc Hc Cc dir I $$ Htc Ht HI with ⟨%hm, Htc, HI⟩
  iframe HI
  isplitr
  · ipureintro; exact htc.2.2.2.2.1 dir hm
  iexists T
  iframe Ha Hm
  isplitr
  · ipureintro; exact Ho
  isplitr
  · ipureintro; exact Hi
  iexists M
  iframe HLa Hpr Hbig
  isplitr
  · ipureintro; exact HZ
  isplitr
  · ipureintro; exact HZ0
  iexists Tc, Hc, Cc, S
  iframe Htc
  ipureintro; exact htc

/-- `walTailsRes_hardLook` under `hard` (`WAL.ReadAll.spec`'s witness, F12 (D1)). -/
theorem walTailsRes_hardIf (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (dir : GoString) (I : GMap GoString Nat) (hard : Bool) :
    ⊢ walTailsRes (W := W) C Mr s Ls F -∗
      (if hard then walDecStopI (W := W) dir (incOf I dir) else (True : IProp GF)) -∗ walIncQ (W := W) I -∗
      ⌜hard = true → hardIn C Mr s Ls dir⌝ ∗ walTailsRes (W := W) C Mr s Ls F ∗ walIncQ (W := W) I := by
  iintro Htl Hh HI
  cases hard
  · iframe Htl HI; ipureintro; intro h; cases h
  · isimp only [↓reduceIte] at Hh
    icases walTailsRes_hardLook C Mr s Ls F dir I $$ Htl Hh HI with ⟨%h, Htl, HI⟩
    iframe Htl HI; ipureintro; exact fun _ => h

/-- **`walTailsRes` with the torn directories restricted to `P`** (`walTailsRes_bump`'s result: `P` the
directories whose incarnation the bump kept; `walTailsRes_discard` takes it with `¬ P dir`). -/
def walTailsResP (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (P : GoString → Prop) : IProp GF :=
  letI := walAllG (W := W)
  iprop(∃ T : GMap GoString GName, walTailsAuth (W := W) T ∗ ⌜TailsOnly T Ls F⌝ ∗
    ⌜WalTailIdle C Mr s Ls T⌝ ∗
    ([∗map] dir ↦ γ ∈ T, ∃ (d : WalDur) (lay : WalLay) (g : SegG),
      ⌜s.wal !! dir = some d ∧ Ls !! dir = some lay ∧ lay.segs.getLast? = some g ∧ TailZ0 lay ∧
        TailBound C Mr d lay⌝ ∗
      ghostVar γ (1 : Qp).half (tailG d lay g.ino (F !! g.ino))) ∗
      walLentRes (W := W) T Ls (fun b d => P d ∧ tornClean C Mr s Ls b d))

theorem walTailsResP_weak (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (P : GoString → Prop) :
    walTailsResP (W := W) C Mr s Ls F P ⊢ walTailsRes (W := W) C Mr s Ls F := by
  unfold walTailsResP walTailsRes
  letI := walAllG (W := W)
  iintro ⟨%T, Ha, %Ho, %Hi, Hm, HL⟩
  iexists T
  iframe Ha Hm
  isplitr
  · ipureintro; exact Ho
  isplitr
  · ipureintro; exact Hi
  iapply walLentRes_tt _ (fun _ _ d h => h.2) (fun d h => h.2) $$ HL

/-- **The open handles' tails across a bump of the incarnations** (`walLentRes_bump`). -/
theorem walTailsRes_bump (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) {Lk : GMap GoString Nat} :
    ⊢ walTailsFrag (W := W) ∅ Lk -∗ walTailsRes (W := W) C Mr s Ls F -∗ walTailsFrag (W := W) ∅ Lk ∗
      ∃ I : GMap GoString Nat, walIncS (W := W) I ∗
      ∀ I' : GMap GoString Nat, ⌜∀ d, incOf I d ≤ incOf I' d⌝ -∗ walIncS (W := W) I' -∗
        walTailsResP (W := W) C Mr s Ls F (fun d => incOf I' d = incOf I d) := by
  unfold walTailsRes walTailsResP
  letI := walAllG (W := W)
  iintro Htf ⟨%T, Ha, %Ho, %Hi, Hm, HL⟩
  -- no tail registered (Discard holds `walTailsFrag ∅`): `walLentRes_bump`'s premise
  icases walTails_agree (W := W) T ∅ $$ Ha Htf with %hT
  icases walLentRes_bump T Ls hT $$ HL with ⟨%I, HIs, HL⟩
  iframe Htf
  iexists I
  iframe HIs
  iintro %I' %hI HI'
  iexists T
  iframe Ha Hm
  isplitr
  · ipureintro; exact Ho
  isplitr
  · ipureintro; exact Hi
  iapply HL $$ %I' %hI HI'

/-- **The keys' authority and the open handles' tails across a bump of the incarnations** (`Discard`'s
commits; W1 Type bytes: `walDirKeysAuth_bump` and `walTailsRes_bump`, their sixteenths an eighth). -/
theorem walKeysTails_bump (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) (K : GMap GoString (Fs.Ino × List GoString)) {Lk : GMap GoString Nat} :
    ⊢ walDirKeysAuth (W := W) K -∗ walTailsRes (W := W) C Mr s Ls F -∗ walTailsFrag (W := W) ∅ Lk -∗
      walTailsFrag (W := W) ∅ Lk ∗ ∃ I : GMap GoString Nat, walIncE (W := W) I ∗
      ∀ (I' : GMap GoString Nat) (K' : GMap GoString (Fs.Ino × List GoString)),
        ⌜(∀ d, incOf I d ≤ incOf I' d) ∧
          ∀ d x, K' !! d = some x ↔ (incOf I' d = incOf I d ∧ K !! d = some x)⌝ -∗
        walIncE (W := W) I' -∗ walDirKeysAuth (W := W) K' ∗
          walTailsResP (W := W) C Mr s Ls F (fun d => incOf I' d = incOf I d) := by
  iintro Hdk Htl Htf
  icases walDirKeysAuth_bump K $$ Hdk with ⟨%I, HI1, Hdk⟩
  icases walTailsRes_bump C Mr s Ls F $$ Htf Htl with ⟨Htf, %I2, HI2, Htl⟩
  iframe Htf
  icases (show walIncS (W := W) I -∗ walIncS (W := W) I2 -∗ ⌜I = I2⌝ by
      unfold walIncS; letI := walAllG (W := W); iintro H1 H2; iapply ghostVar_agree $$ H1 H2) $$ HI1 HI2 with %e
  subst e
  iexists I
  isplitl [HI1 HI2]
  · iapply (walIncE_split (W := W) I).2; iframe HI1 HI2
  iintro %I' %K' %hh HE
  icases (walIncE_split (W := W) I').1 $$ HE with ⟨HE1, HE2⟩
  isplitl [Hdk HE1]
  · iapply Hdk $$ %I' %K' %hh HE1
  · iapply Htl $$ %I' %hh.1 HE2

/-- **The tails as the WAL state changes elsewhere than the histories and metadata** (`named`, the
mark, the purge bounds). -/
theorem walTailsRes_mono (C : WalCodec) (Mr : WalMarshal) (s s' : AbsDiskState) (Ls : GMap GoString WalLay) (F : GMap Ino SegFl)
    (h : ∀ dir d, s.wal !! dir = some d →
      ∃ d', s'.wal !! dir = some d' ∧ d'.H = d.H ∧ d'.metadata = d.metadata)
    (h' : ∀ dir d', s'.wal !! dir = some d' →
      ∃ d, s.wal !! dir = some d ∧ d'.H = d.H ∧ d'.metadata = d.metadata) :
    walTailsRes (W := W) C Mr s Ls F ⊢ walTailsRes (W := W) C Mr s' Ls F := by
  unfold walTailsRes
  letI := walAllG (W := W)
  iintro ⟨%T, Ha, %Ho, %Hi, Hm, HL⟩
  have htt : ∀ k, k ≠ .clean → ∀ d, tornClean C Mr s Ls k d → tornClean C Mr s' Ls k d := by
    intro k hk
    cases k
    · rintro dir ⟨d, lay, hd, hl, ht, hth⟩
      obtain ⟨d', hd', hH, hmd⟩ := h dir d hd
      exact ⟨d', lay, hd', hl, ht.congr hH hmd, hth.congr hH hmd⟩
    · rintro dir ⟨d, lay, hd, hl, ht, hth, hhh⟩
      obtain ⟨d', hd', hH, hmd⟩ := h dir d hd
      exact ⟨d', lay, hd', hl, ht.congr hH hmd, fun h2 => hth (h2.congr hH.symm hmd.symm), hhh.congr hH hmd⟩
    · exact absurd rfl hk
  ihave HL := walLentRes_tt (tornClean C Mr s' Ls) htt $$ HL
  iexists T
  iframe Ha HL
  isplitr
  · ipureintro; exact Ho
  isplitr
  · ipureintro; exact Hi.mono h'
  iapply BigSepM.bigSepM_mono_of_forall _ $$ Hm
  intro dir γ
  iintro ⟨%d, %lay, %g, %hp, Hv⟩
  obtain ⟨d', hd', hH, hmd⟩ := h dir d hp.1
  iexists d', lay, g
  have e : tailG d' lay g.ino (F !! g.ino) = tailG d lay g.ino (F !! g.ino) := by
    simp [tailG, hH, hmd]
  rw [e]
  iframe Hv
  ipureintro
  exact ⟨hd', hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.congr hH hmd⟩

/-- **A segment's program halves, parked** (`walParked`): of its inode's `OsMeta` and of bytes from
0 on, as many as the segment's. Not `segRes g` itself: the contents are the segment's (by agreement
with the invariant's halves, `segResF`) only while no change is in flight on it, and an open handle
changes its tail's contents in the layout (`walInvBody_tail`, `TailAcc.lean`) with the tail's halves
out, so the parked entry of a segment must not depend on its contents. -/
def segResP (g : SegG) : IProp GF :=
  iprop(∃ (m : OsMeta) (bs : List ByteG), osMeta (L := L) g.ino (DFrac.own (1 : Qp).half) m ∗
    osBytes (L := L) g.ino 0 (DFrac.own (1 : Qp).half) bs ∗ ⌜bs.length = g.bs.length⌝)

theorem segRes_segResP (g : SegG) : segRes (L := L) g ⊢ segResP (L := L) g := by
  unfold segRes segResP
  iintro ⟨Hm, Hb⟩
  iexists g.om, g.bs
  iframe Hm Hb
  ipureintro; rfl

/-- **The pipeline names, parked** (W3/W5's gap 3; part of `walParked`, `T` the record's directories
out): for each directory of `Jt` (a superset of the WALs': each WAL's directory inode `lay.j` at its
key), both pipeline names' whole claims (`walTmpsRes`, with any leftover `N.tmp` file whole) but those
of the directories `T`, which a write-mode handle holds (`Open` takes its WAL's, `Close` puts them back,
a new WAL's are its creator's). -/
def walTmpParked0 (Ls : GMap GoString WalLay) (T : List GoString) : IProp GF :=
  iprop(∃ (Jt : GMap GoString Ino),
    ⌜∀ dir lay, Ls !! dir = some lay → Jt !! dir = some lay.j⌝ ∗
    [∗map] dir ↦ J ∈ Jt, if dir ∈ T then emp else walTmpsRes (hG := ⟨G, L⟩) J)

instance walTmpParked0_timeless (Ls : GMap GoString WalLay) (T : List GoString) :
    Timeless (walTmpParked0 (G := G) (L := L) Ls T) := by
  unfold walTmpParked0
  haveI : ∀ (T : List GoString) (dir : GoString) (J : Ino), Timeless (iprop(if dir ∈ T then iprop(emp)
      else walTmpsRes (hG := ⟨G, L⟩) J) : IProp GF) :=
    fun T dir J => by split <;> infer_instance
  infer_instance

/-- **The parked pipeline names under a change of layouts** with the same directories (the tail's
steps, a cut). -/
theorem walTmpParked0_congr (Ls Ls' : GMap GoString WalLay) (T : List GoString)
    (hL : ∀ dir lay', Ls' !! dir = some lay' → ∃ lay, Ls !! dir = some lay ∧ lay.j = lay'.j) :
    walTmpParked0 (G := G) (L := L) Ls T ⊢ walTmpParked0 (G := G) (L := L) Ls' T := by
  unfold walTmpParked0
  iintro ⟨%Jt, %hp, Hm⟩
  iexists Jt
  iframe Hm
  ipureintro
  intro dir lay' hl'
  obtain ⟨lay, hl, hj⟩ := hL dir lay' hl'
  rw [← hj]; exact hp dir lay hl

/-- The layout at a key replaced by one of the same directory (the tail's steps, a cut). -/
theorem walTmpParked0_insert (Ls : GMap GoString WalLay) (T : List GoString) (dir : GoString)
    (lay lay' : WalLay) (hl : Ls !! dir = some lay) (hj : lay'.j = lay.j) :
    walTmpParked0 (G := G) (L := L) Ls T ⊢ walTmpParked0 (G := G) (L := L) (<[dir := lay']> Ls) T := by
  refine walTmpParked0_congr Ls _ T (fun dir' l hl' => ?_)
  by_cases hd : dir' = dir
  · subst hd
    rw [GMap.lookup_insert_eq] at hl'
    cases hl'
    exact ⟨lay, hl, hj.symm⟩
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm hd)] at hl'
    exact ⟨l, hl', rfl⟩

/-- **A new WAL's pipeline names are out** (`Create`'s commit; its directory into the record's `T`):
its key's entry is replaced (what was parked there, if anything, dropped). -/
theorem walTmpParked0_create (Ls : GMap GoString WalLay) (T : List GoString) (dir : GoString)
    (lay : WalLay) :
    walTmpParked0 (G := G) (L := L) Ls T ⊢
      walTmpParked0 (G := G) (L := L) (<[dir := lay]> Ls) (dir :: T) := by
  classical
  unfold walTmpParked0
  iintro ⟨%Jt, %hp, Hm⟩
  iexists <[dir := lay.j]> Jt
  isplitr
  · ipureintro
    intro dir' lay' hl'
    by_cases hd : dir' = dir
    · subst hd
      rw [GMap.lookup_insert_eq] at hl'
      cases hl'
      rw [GMap.lookup_insert_eq]
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hd)] at hl'
      rw [GMap.lookup_insert_ne _ _ (Ne.symm hd)]
      exact hp dir' lay' hl'
  have hdel : ([∗map] dir' ↦ J ∈ Jt, if dir' ∈ T then emp else walTmpsRes (hG := ⟨G, L⟩) J) ⊢
      [∗map] dir' ↦ J ∈ GMap.delete dir Jt,
        if dir' ∈ dir :: T then emp else walTmpsRes (hG := ⟨G, L⟩) J := by
    refine Entails.trans (BigSepM.bigSepM_subseteq (GMap.delete_subseteq Jt dir))
      (BigSepM.bigSepM_mono (fun {k J} hk => ?_))
    have hkd : k ≠ dir := by
      intro e; subst e
      have h2 : get? (GMap.delete k Jt) k = none := GMap.lookup_delete_eq Jt k
      rw [h2] at hk; cases hk
    have e : (k ∈ dir :: T) ↔ k ∈ T := by simp [hkd]
    simp only [propext e]
    exact .rfl
  iapply (BigSepM.bigSepM_insert_delete (Φ := fun (dir' : GoString) (J : Ino) =>
    iprop(if dir' ∈ dir :: T then emp else walTmpsRes (hG := ⟨G, L⟩) J))).2
  isplitr
  · rw [if_pos (List.mem_cons_self ..)]; iempintro
  iapply hdel $$ Hm

/-- **`Open` takes its WAL's pipeline names** (its directory into the record's `T`). -/
theorem walTmpParked0_take (Ls : GMap GoString WalLay) (T : List GoString) (dir : GoString)
    (lay : WalLay) (hl : Ls !! dir = some lay) (hT : dir ∉ T) :
    walTmpParked0 (G := G) (L := L) Ls T ⊢
      walTmpParked0 (G := G) (L := L) Ls (dir :: T) ∗ walTmpsRes (hG := ⟨G, L⟩) lay.j := by
  classical
  unfold walTmpParked0
  iintro ⟨%Jt, %hp, Hm⟩
  have hJ := hp dir lay hl
  ihave Hm := (BigSepM.bigSepM_delete (Φ := fun (dir' : GoString) (J : Ino) =>
    iprop(if dir' ∈ T then emp else walTmpsRes (hG := ⟨G, L⟩) J)) hJ).1 $$ Hm
  icases Hm with ⟨Hd, Hm⟩
  rw [if_neg hT]
  iframe Hd
  iexists Jt
  isplitr
  · ipureintro; exact hp
  iapply (BigSepM.bigSepM_delete (Φ := fun (dir' : GoString) (J : Ino) =>
    iprop(if dir' ∈ dir :: T then emp else walTmpsRes (hG := ⟨G, L⟩) J)) hJ).2
  isplitr
  · rw [if_pos (List.mem_cons_self ..)]; iempintro
  iapply BigSepM.bigSepM_mono (fun {k J} hk => ?_) $$ Hm
  have hkd : k ≠ dir := by
    intro e; subst e
    have h2 : get? (delete Jt k) k = none := GMap.lookup_delete_eq Jt k
    rw [h2] at hk; cases hk
  have e : (k ∈ dir :: T) ↔ k ∈ T := by simp [hkd]
  simp only [propext e]
  exact .rfl

/-- **The put-back of a WAL's pipeline names** (`Close`, an `Open` failing after its pin): its
directory off the record's `T`. -/
theorem walTmpParked0_put (Ls : GMap GoString WalLay) (T : List GoString) (dir : GoString)
    (lay : WalLay) (hl : Ls !! dir = some lay) :
    walTmpParked0 (G := G) (L := L) Ls T ∗ walTmpsRes (hG := ⟨G, L⟩) lay.j ⊢
      walTmpParked0 (G := G) (L := L) Ls (T.filter (· ≠ dir)) := by
  classical
  unfold walTmpParked0
  iintro ⟨⟨%Jt, %hp, Hm⟩, Hd⟩
  have hJ := hp dir lay hl
  ihave Hm := (BigSepM.bigSepM_delete (Φ := fun (dir' : GoString) (J : Ino) =>
    iprop(if dir' ∈ T then emp else walTmpsRes (hG := ⟨G, L⟩) J)) hJ).1 $$ Hm
  icases Hm with ⟨-, Hm⟩
  iexists Jt
  isplitr
  · ipureintro; exact hp
  iapply (BigSepM.bigSepM_delete (Φ := fun (dir' : GoString) (J : Ino) =>
    iprop(if dir' ∈ T.filter (· ≠ dir) then emp else walTmpsRes (hG := ⟨G, L⟩) J)) hJ).2
  isplitl [Hd]
  · rw [if_neg (by simp)]; iexact Hd
  iapply BigSepM.bigSepM_mono (fun {k J} hk => ?_) $$ Hm
  have hkd : k ≠ dir := by
    intro e; subst e
    have h2 : get? (delete Jt k) k = none := GMap.lookup_delete_eq Jt k
    rw [h2] at hk; cases hk
  have e : (k ∈ T.filter (· ≠ dir)) ↔ k ∈ T := by simp [hkd]
  simp only [propext e]
  exact .rfl

/-- **The invariant's halves of the WAL directories' pipeline names** (step 2 (B), the
tester's `walFoRes`): for each directory of `Jh` (a superset of the WALs', each WAL's directory inode
at its key), both pipeline names' invariant halves (`walTmpsHalf`: each with its `HistFoP`), whether
the program's halves are parked or out. A step on a pipeline name opens the invariant for this half
(`walTmp_osAUnc`); a crash reads it (`walInv_crash`: no directory at a pipeline name). -/
def walTmpHalves (Ls : GMap GoString WalLay) : IProp GF :=
  iprop(∃ (Jh : GMap GoString Ino),
    ⌜∀ dir lay, Ls !! dir = some lay → Jh !! dir = some lay.j⌝ ∗
    [∗map] _dir ↦ J ∈ Jh, walTmpsHalf (hG := ⟨G, L⟩) J)

instance walTmpHalves_timeless (Ls : GMap GoString WalLay) :
    Timeless (walTmpHalves (G := G) (L := L) Ls) := by
  unfold walTmpHalves; infer_instance

/-- **The pipeline names, parked** (`walTmpParked0`), with the invariant's halves (`walTmpHalves`). -/
def walTmpParked (Ls : GMap GoString WalLay) (T : List GoString) : IProp GF :=
  iprop(walTmpParked0 (G := G) (L := L) Ls T ∗ walTmpHalves (G := G) (L := L) Ls)

instance walTmpParked_timeless (Ls : GMap GoString WalLay) (T : List GoString) :
    Timeless (walTmpParked (G := G) (L := L) Ls T) := by
  unfold walTmpParked; infer_instance

theorem walTmpHalves_congr (Ls Ls' : GMap GoString WalLay)
    (hL : ∀ dir lay', Ls' !! dir = some lay' → ∃ lay, Ls !! dir = some lay ∧ lay.j = lay'.j) :
    walTmpHalves (G := G) (L := L) Ls ⊢ walTmpHalves (G := G) (L := L) Ls' := by
  unfold walTmpHalves
  iintro ⟨%Jh, %hp, Hm⟩
  iexists Jh
  iframe Hm
  ipureintro
  intro dir lay' hl'
  obtain ⟨lay, hl, hj⟩ := hL dir lay' hl'
  rw [← hj]; exact hp dir lay hl

theorem walTmpParked_congr (Ls Ls' : GMap GoString WalLay) (T : List GoString)
    (hL : ∀ dir lay', Ls' !! dir = some lay' → ∃ lay, Ls !! dir = some lay ∧ lay.j = lay'.j) :
    walTmpParked (G := G) (L := L) Ls T ⊢ walTmpParked (G := G) (L := L) Ls' T := by
  unfold walTmpParked
  iintro ⟨H0, Hh⟩
  isplitl [H0]
  · iapply walTmpParked0_congr Ls Ls' T hL $$ H0
  · iapply walTmpHalves_congr Ls Ls' hL $$ Hh

theorem walTmpParked_insert (Ls : GMap GoString WalLay) (T : List GoString) (dir : GoString)
    (lay lay' : WalLay) (hl : Ls !! dir = some lay) (hj : lay'.j = lay.j) :
    walTmpParked (G := G) (L := L) Ls T ⊢ walTmpParked (G := G) (L := L) (<[dir := lay']> Ls) T := by
  refine walTmpParked_congr Ls _ T (fun dir' l hl' => ?_)
  by_cases hd : dir' = dir
  · subst hd
    rw [GMap.lookup_insert_eq] at hl'
    cases hl'
    exact ⟨lay, hl, hj.symm⟩
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm hd)] at hl'
    exact ⟨l, hl', rfl⟩

/-- **A new WAL's directory's invariant halves** (`Create`'s commit): its key's entry replaced. -/
theorem walTmpHalves_create (Ls : GMap GoString WalLay) (dir : GoString) (lay : WalLay) :
    walTmpHalves (G := G) (L := L) Ls ∗ walTmpsHalf (hG := ⟨G, L⟩) lay.j ⊢
      walTmpHalves (G := G) (L := L) (<[dir := lay]> Ls) := by
  classical
  unfold walTmpHalves
  iintro ⟨⟨%Jh, %hp, Hm⟩, Hn⟩
  iexists <[dir := lay.j]> Jh
  isplitr
  · ipureintro
    intro dir' lay' hl'
    by_cases hd : dir' = dir
    · subst hd
      rw [GMap.lookup_insert_eq] at hl'
      cases hl'
      rw [GMap.lookup_insert_eq]
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hd)] at hl'
      rw [GMap.lookup_insert_ne _ _ (Ne.symm hd)]
      exact hp dir' lay' hl'
  iapply (BigSepM.bigSepM_insert_delete (Φ := fun (_ : GoString) (J : Ino) =>
    walTmpsHalf (hG := ⟨G, L⟩) J)).2
  iframe Hn
  iapply BigSepM.bigSepM_subseteq (GMap.delete_subseteq Jh dir) $$ Hm

/-- **A new WAL's pipeline names are out, its invariant halves in** (`Create`'s commit). -/
theorem walTmpParked_create (Ls : GMap GoString WalLay) (T : List GoString) (dir : GoString)
    (lay : WalLay) :
    walTmpParked (G := G) (L := L) Ls T ∗ walTmpsHalf (hG := ⟨G, L⟩) lay.j ⊢
      walTmpParked (G := G) (L := L) (<[dir := lay]> Ls) (dir :: T) := by
  unfold walTmpParked
  iintro ⟨⟨H0, Hh⟩, Hn⟩
  isplitl [H0]
  · iapply walTmpParked0_create Ls T dir lay $$ H0
  · iapply walTmpHalves_create Ls dir lay $$ [$Hh $Hn]

theorem walTmpParked_take (Ls : GMap GoString WalLay) (T : List GoString) (dir : GoString)
    (lay : WalLay) (hl : Ls !! dir = some lay) (hT : dir ∉ T) :
    walTmpParked (G := G) (L := L) Ls T ⊢
      walTmpParked (G := G) (L := L) Ls (dir :: T) ∗ walTmpsRes (hG := ⟨G, L⟩) lay.j := by
  unfold walTmpParked
  iintro ⟨H0, Hh⟩
  ihave ⟨H0, Hr⟩ := walTmpParked0_take Ls T dir lay hl hT $$ H0
  iframe

theorem walTmpParked_put (Ls : GMap GoString WalLay) (T : List GoString) (dir : GoString)
    (lay : WalLay) (hl : Ls !! dir = some lay) :
    walTmpParked (G := G) (L := L) Ls T ∗ walTmpsRes (hG := ⟨G, L⟩) lay.j ⊢
      walTmpParked (G := G) (L := L) Ls (T.filter (· ≠ dir)) := by
  unfold walTmpParked
  iintro ⟨⟨H0, Hh⟩, Hd⟩
  iframe Hh
  iapply walTmpParked0_put Ls T dir lay hl $$ [$H0 $Hd]

/-- **One pipeline name's invariant half, out and back.** -/
theorem walTmpsHalf_acc (j : Ino) (b : GoString) (hb : b ∈ walTmps) :
    walTmpsHalf (hG := ⟨G, L⟩) j ⊢
      tmpHalf (hG := ⟨G, L⟩) j b ∗ (tmpHalf (hG := ⟨G, L⟩) j b -∗ walTmpsHalf (hG := ⟨G, L⟩) j) := by
  unfold walTmpsHalf walTmps
  simp only [walTmps, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · iintro ⟨H0, H1, -⟩
    iframe H0
    iintro H0
    iframe H0 H1
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  · iintro ⟨H0, H1, -⟩
    iframe H1
    iintro H1
    iframe H0 H1
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro

/-- **A WAL's pipeline name's invariant half, out and back** (`walTmp_osAUnc`, the cut's rename). -/
theorem walTmpParked_acc (Ls : GMap GoString WalLay) (T : List GoString) (dir : GoString)
    (lay : WalLay) (hl : Ls !! dir = some lay) (b : GoString) (hb : b ∈ walTmps) :
    walTmpParked (G := G) (L := L) Ls T ⊢
      tmpHalf (hG := ⟨G, L⟩) lay.j b ∗
        (tmpHalf (hG := ⟨G, L⟩) lay.j b -∗ walTmpParked (G := G) (L := L) Ls T) := by
  unfold walTmpParked walTmpHalves
  iintro ⟨H0, %Jh, %hp, Hm⟩
  ihave ⟨Hd, Hcl⟩ := (BigSepM.bigSepM_lookup_acc (Φ := fun (_ : GoString) (J : Ino) =>
    walTmpsHalf (hG := ⟨G, L⟩) J) (hp dir lay hl)).1 $$ Hm
  ihave ⟨Hb, Hbcl⟩ := walTmpsHalf_acc lay.j b hb $$ Hd
  iframe Hb
  iintro Hb
  iframe H0
  iexists Jh
  isplitr
  · ipureintro; exact hp
  iapply Hcl
  iapply Hbcl $$ Hb

/-- **No change in flight while no tail is registered** (the program's half of the tails' authority
empty: the lock token's, or a holder's of what is out with no tail record). -/
theorem walTailsRes_none (C : WalCodec) (Mr : WalMarshal) (s : AbsDiskState) (Ls : GMap GoString WalLay)
    (F : GMap Ino SegFl) :
    ⊢ walTailsRes (W := W) C Mr s Ls F -∗ walTailsFrag (W := W) ∅ -∗
      ⌜∀ i, F !! i = none⌝ ∗ walTailsRes (W := W) C Mr s Ls F ∗ walTailsFrag (W := W) ∅ := by
  unfold walTailsRes
  iintro ⟨%T, Ha, %Ho, %Hi, Hm, HL⟩ Hf
  icases walTails_agree (W := W) T ∅ $$ Ha Hf with %hT
  subst hT
  iframe Hf
  isplitr
  · ipureintro; exact Ho.none_of_empty
  iexists ∅
  iframe Ha Hm HL
  ipureintro; exact ⟨Ho, Hi⟩

/-- **A name lent out of a WAL directory's others** (`walOthers`): the pseudo-key `(j, .only [b])` in
the record of what is out (`WalOut.D`). A claim's key there is always an `.except` one (a WAL
directory's, `WalDirClaimOf`), so the two never meet. `Repair` lends its `<seg>.wal.broken` across the
steps that write it. -/
def lendKey (j : Ino) (b : GoString) : Ino × NameSet := (j, .only [b])

/-- **The entries of a WAL directory's claim the invariant owns** (`walOthers`): those of `E` (the
claim's current entries) at its non-`.wal` names, but those lent (`lendKey j b ∈ D`). -/
def othersOf (D : List (Ino × NameSet)) (j : Ino) (E : Ents) : Ents :=
  GMap.filter (fun b _ => !walNameP b && !decide (lendKey j b ∈ D)) E

theorem othersOf_lookup (D : List (Ino × NameSet)) (j : Ino) (E : Ents) (b : GoString) :
    othersOf D j E !! b = if walNameP b = false ∧ lendKey j b ∉ D then E !! b else none := by
  unfold othersOf
  rw [GMap.lookup_filter]
  cases E !! b <;> by_cases h1 : walNameP b = false <;> by_cases h2 : lendKey j b ∈ D <;> simp [h1, h2]

/-- Entries agreeing off the `.wal` names: the same others. -/
theorem othersOf_congr {D : List (Ino × NameSet)} {j : Ino} {E E' : Ents}
    (h : ∀ b, walNameP b = false → E' !! b = E !! b) : othersOf D j E' = othersOf D j E := by
  apply GMap.ext; intro b
  show othersOf D j E' !! b = othersOf D j E !! b
  rw [othersOf_lookup, othersOf_lookup]
  split
  · next hb => exact h b hb.1
  · rfl

/-- Records agreeing on the names lent from `j`: the same others. -/
theorem othersOf_congrD {D D' : List (Ino × NameSet)} {j : Ino} (E : Ents)
    (h : ∀ b, lendKey j b ∈ D' ↔ lendKey j b ∈ D) : othersOf D' j E = othersOf D j E := by
  apply GMap.ext; intro b
  show othersOf D' j E !! b = othersOf D j E !! b
  rw [othersOf_lookup, othersOf_lookup]
  simp only [h b]

/-- A claim's key (an `.except` one) added: no name lent. -/
theorem lendKey_cons_except {D : List (Ino × NameSet)} {j j' : Ino} {X : List GoString} (b : GoString) :
    lendKey j b ∈ (j', NameSet.except X) :: D ↔ lendKey j b ∈ D := by
  simp [lendKey]

/-- A claim's key (an `.except` one) removed: no name lent. -/
theorem lendKey_filter_except {D : List (Ino × NameSet)} {j j' : Ino} {X : List GoString} (b : GoString) :
    lendKey j b ∈ D.filter (· ≠ (j', NameSet.except X)) ↔ lendKey j b ∈ D := by
  simp [lendKey]

/-- **The others of the WAL directory `j`, owned whole** (`walParked`'s, `tmpEnt`: a leftover file
whole, `trFile`; no directory): what `Repair`'s `O_TRUNC` open of a leftover `<seg>.wal.broken` takes. -/
def walOthers (D : List (Ino × NameSet)) (j : Ino) (E : Ents) : IProp GF :=
  iprop([∗map] _b ↦ n ∈ othersOf D j E, tmpEnt (hG := ⟨G, L⟩) (some n))

/-- Every WAL directory claim's others (`walParked`'s last part). -/
def walOthersL (Ls : GMap GoString WalLay) (D : List (Ino × NameSet)) (cl : List Claim) : IProp GF :=
  iprop([∗list] c ∈ cl, if WalDirClaimOf Ls c then walOthers (L := L) D c.1 c.2.2.cur else emp)

instance walOthersL_timeless (Ls : GMap GoString WalLay) (D : List (Ino × NameSet)) (cl : List Claim) :
    Timeless (walOthersL (L := L) Ls D cl) := by
  unfold walOthersL walOthers
  haveI : ∀ c : Claim, Timeless (iprop(if WalDirClaimOf Ls c then
      iprop([∗map] _b ↦ n ∈ othersOf D c.1 c.2.2.cur, tmpEnt (hG := ⟨G, L⟩) (some n)) else iprop(emp)) :
      IProp GF) := fun c => by split <;> infer_instance
  infer_instance

/-- `walOthersL` over other directories and another record, claim by claim. -/
theorem walOthersL_mono {Ls Ls' : GMap GoString WalLay} {D D' : List (Ino × NameSet)} {cl : List Claim}
    (h : ∀ c ∈ cl, WalDirClaimOf Ls' c → WalDirClaimOf Ls c ∧
      othersOf D' c.1 c.2.2.cur = othersOf D c.1 c.2.2.cur) :
    walOthersL (L := L) Ls D cl ⊢ walOthersL (L := L) Ls' D' cl := by
  unfold walOthersL
  refine BigSepL.bigSepL_mono (fun {k c} hk => ?_)
  have hc := List.mem_of_getElem? hk
  by_cases h' : WalDirClaimOf Ls' c
  · obtain ⟨h1, h2⟩ := h c hc h'
    rw [if_pos h', if_pos h1]
    unfold walOthers
    rw [h2]
  · rw [if_neg h']; iintro -; iempintro

/-- No entry at a non-`.wal` name: no others. -/
theorem walOthers_none {D : List (Ino × NameSet)} {j : Ino} {E : Ents}
    (h : ∀ b, walNameP b = false → E !! b = none) : ⊢ walOthers (L := L) D j E := by
  have e : othersOf D j E = ∅ := by
    apply GMap.ext; intro b
    show othersOf D j E !! b = (∅ : Ents) !! b
    rw [othersOf_lookup, GMap.lookup_empty]
    split
    · next hb => exact h b hb.1
    · rfl
  unfold walOthers
  rw [e]
  iapply BigSepM.bigSepM_empty.2; iempintro

/-- A WAL directory's claim is one by its key. -/
theorem walDirClaimOf_key {Ls : GMap GoString WalLay} {c c' : Claim} (h1 : c'.1 = c.1)
    (h2 : c'.2.1 = c.2.1) : WalDirClaimOf Ls c' ↔ WalDirClaimOf Ls c := by
  unfold WalDirClaimOf; rw [h1, h2]

/-- `walOthersL` with one claim replaced (`l1 ++ c :: l2`), claim by claim. -/
theorem walOthersL_repl {Ls Ls' : GMap GoString WalLay} {D D' : List (Ino × NameSet)}
    {l1 l2 : List Claim} {c c' : Claim}
    (hL : ∀ c1 ∈ l1 ++ l2, WalDirClaimOf Ls' c1 → WalDirClaimOf Ls c1 ∧
      othersOf D' c1.1 c1.2.2.cur = othersOf D c1.1 c1.2.2.cur)
    (hc : WalDirClaimOf Ls' c' → WalDirClaimOf Ls c ∧
      othersOf D' c'.1 c'.2.2.cur = othersOf D c.1 c.2.2.cur) :
    walOthersL (L := L) Ls D (l1 ++ c :: l2) ⊢ walOthersL (L := L) Ls' D' (l1 ++ c' :: l2) := by
  unfold walOthersL
  iintro H
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ H with ⟨H1, H2⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨Hc, H2⟩
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2
  isplitl [H1]
  · have h := walOthersL_mono (L := L) (Ls := Ls) (Ls' := Ls') (D := D) (D' := D') (cl := l1)
      (fun c1 hc1 => hL c1 (List.mem_append_left _ hc1))
    unfold walOthersL at h
    iapply h $$ H1
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
  isplitl [Hc]
  · by_cases h' : WalDirClaimOf Ls' c'
    · obtain ⟨h1, h2⟩ := hc h'
      rw [if_pos h', if_pos h1]
      unfold walOthers
      rw [h2]; iexact Hc
    · rw [if_neg h']; iclear Hc; iempintro
  · have h := walOthersL_mono (L := L) (Ls := Ls) (Ls' := Ls') (D := D) (D' := D') (cl := l2)
      (fun c1 hc1 => hL c1 (List.mem_append_right _ hc1))
    unfold walOthersL at h
    iapply h $$ H2

theorem lendKey_inj {j j' : Ino} {b b' : GoString} : lendKey j b = lendKey j' b' ↔ j = j' ∧ b = b' := by
  simp [lendKey]

/-- **A name lent at its create** (`Repair`'s absent `.broken`): the entries changed only there,
absent before; the same others. -/
theorem othersOf_lend {D : List (Ino × NameSet)} {j : Ino} {E E' : Ents} {bt : GoString}
    (hE : E !! bt = none) (hE' : ∀ b, b ≠ bt → E' !! b = E !! b) :
    othersOf (lendKey j bt :: D) j E' = othersOf D j E := by
  apply GMap.ext; intro b
  show othersOf _ j E' !! b = othersOf D j E !! b
  rw [othersOf_lookup, othersOf_lookup]
  by_cases hb : b = bt
  · subst hb
    rw [if_neg (fun h => h.2 (List.mem_cons_self ..)), hE]
    split <;> rfl
  · have e : lendKey j b ∈ lendKey j bt :: D ↔ lendKey j b ∈ D := by
      simp only [List.mem_cons, lendKey_inj, hb, and_false, false_or]
    simp only [e, hE' b hb]

/-- A name lent from another directory: the same others. -/
theorem othersOf_lend_ne {D : List (Ino × NameSet)} {j j' : Ino} {E : Ents} {bt : GoString}
    (hj : j' ≠ j) : othersOf (lendKey j bt :: D) j' E = othersOf D j' E :=
  othersOf_congrD E (fun b => by
    simp only [List.mem_cons, lendKey_inj, hj, false_and, false_or])

/-- **A name lent out of the others** (`Repair`'s leftover `.broken`, for its `O_TRUNC`): its file. -/
theorem walOthers_lend {D : List (Ino × NameSet)} {j : Ino} {E : Ents} {bt : GoString} {n : Node}
    (hw : walNameP bt = false) (hD : lendKey j bt ∉ D) (hE : E !! bt = some n) :
    walOthers (L := L) D j E ⊢
      tmpEnt (hG := ⟨G, L⟩) (some n) ∗ walOthers (L := L) (lendKey j bt :: D) j E := by
  have h1 : othersOf D j E !! bt = some n := by
    rw [othersOf_lookup, if_pos ⟨hw, hD⟩, hE]
  have e : othersOf (lendKey j bt :: D) j E = GMap.delete bt (othersOf D j E) := by
    apply GMap.ext; intro b
    show othersOf _ j E !! b = GMap.delete bt (othersOf D j E) !! b
    by_cases hb : b = bt
    · subst hb
      rw [GMap.lookup_delete_eq, othersOf_lookup, if_neg (fun h => h.2 (List.mem_cons_self ..))]
    · rw [GMap.lookup_delete_ne _ (Ne.symm hb), othersOf_lookup, othersOf_lookup]
      have e : lendKey j b ∈ lendKey j bt :: D ↔ lendKey j b ∈ D := by
        simp only [List.mem_cons, lendKey_inj, hb, and_false, false_or]
      simp only [e]
  unfold walOthers
  rw [e]
  exact (BigSepM.bigSepM_delete (Φ := fun (_ : GoString) (n : Node) => tmpEnt (hG := ⟨G, L⟩) (some n))
    h1).1

/-- **A lent name given back** (its file). -/
theorem walOthers_unlend {D : List (Ino × NameSet)} {j : Ino} {E : Ents} {bt : GoString} {n : Node}
    (hw : walNameP bt = false) (hD : lendKey j bt ∈ D) (hE : E !! bt = some n) :
    walOthers (L := L) D j E ∗ tmpEnt (hG := ⟨G, L⟩) (some n) ⊢
      walOthers (L := L) (D.filter (· ≠ lendKey j bt)) j E := by
  have h1 : othersOf D j E !! bt = none := by
    rw [othersOf_lookup, if_neg (fun h => h.2 hD)]
  have e : othersOf (D.filter (· ≠ lendKey j bt)) j E = <[bt := n]> (othersOf D j E) := by
    apply GMap.ext; intro b
    show othersOf _ j E !! b = (<[bt := n]> (othersOf D j E)) !! b
    by_cases hb : b = bt
    · subst hb
      rw [GMap.lookup_insert, othersOf_lookup, if_pos ⟨hw, by simp⟩, hE]
    · rw [GMap.lookup_insert_ne _ _ (Ne.symm hb), othersOf_lookup, othersOf_lookup]
      have e : lendKey j b ∈ D.filter (· ≠ lendKey j bt) ↔ lendKey j b ∈ D := by
        simp only [List.mem_filter, ne_eq, lendKey_inj, hb, and_false, not_false_eq_true,
          decide_true, and_true]
      simp only [e]
  unfold walOthers
  rw [e]
  iintro ⟨H, Hn⟩
  iapply (BigSepM.bigSepM_insert (Φ := fun (_ : GoString) (n : Node) => tmpEnt (hG := ⟨G, L⟩) (some n))
    h1).2
  iframe H Hn

/-- `walOthersL` with a claim's key added to or removed from the record (no name lent). -/
theorem walOthersL_keyD {Ls : GMap GoString WalLay} {D D' : List (Ino × NameSet)} {cl : List Claim}
    (h : ∀ j b, lendKey j b ∈ D' ↔ lendKey j b ∈ D) :
    walOthersL (L := L) Ls D cl ⊢ walOthersL (L := L) Ls D' cl :=
  walOthersL_mono fun c _ hc => ⟨hc, othersOf_congrD _ (h c.1)⟩

/-- **The program's halves, parked** (W3/W5's gap 2, framed): the parking flag's invariant half
(`walParkAuth b`, `Ghost.lean`) and the record of what is out (`walOutAuth o`, gap A: its other half
is the lock token's, empty, so that `Open` finds nothing out, or the holder's of what is out, so that
a put-back knows exactly what it returns: `Parked.lean`); every segment's program halves (`segResP`)
but those of the inodes `o.O`, and the program's half of every WAL directory's claim
(`WalDirClaimOf`) but those of the keys `o.D`. A handle takes what it needs (`Open`: the opened WAL's
segments from the selected one on and its directory claim) and puts back what it does not keep
(`ReadAll`: all but the tail's); returning a half needs no token (a third half contradicts). And the
pipeline names' claims (`walTmpParked`, gap 3) but those of the directories `o.T`. **A change in
flight only on a segment taken out** (gap B: `F`, the invariant's changes in flight, only on `o.O`),
so the parked segments are idle and their halves the layout's (`Open`'s pin). **Every WAL directory's
others** (`walOthersL`, the W7-W12 log's eleventh session): the files at its claim's non-`.wal` names,
whole, but those lent (`lendKey`, recorded in `o.D`), whether the claim is parked or out: the claim's
history is the invariant's either way (`osClaims`), and only `Repair` changes it at such a name. -/
def walParked (Ls : GMap GoString WalLay) (cl : List Claim) (F : GMap Ino SegFl) : IProp GF :=
  iprop(∃ (b : Bool) (o : WalOut), walParkAuth (W := W) b ∗ walOutAuth (W := W) o ∗
    ⌜∀ i, F !! i ≠ none → i ∈ o.O⌝ ∗
    ([∗list] g ∈ segsAll Ls, if g.ino ∈ o.O then emp else segResP (L := L) g) ∗
    ([∗list] c ∈ cl, if ParkedClaim Ls o.D c then
      osNames (L := L) c.1 c.2.1 (DFrac.own (1 : Qp).half) c.2.2 else emp) ∗
    walTmpParked (G := G) (L := L) Ls o.T ∗ walOthersL (L := L) Ls o.D cl)

instance walParked_timeless (Ls : GMap GoString WalLay) (cl : List Claim) (F : GMap Ino SegFl) :
    Timeless (walParked (L := L) (W := W) Ls cl F) := by
  haveI : ∀ g : SegG, Timeless (segResP (L := L) g) := fun g => by
    unfold segResP osMeta; infer_instance
  haveI : ∀ (j : Ino) (N : NameSet) (q : DFrac) (h : NamesH), Timeless (osNames (L := L) j N q h) :=
    fun _ _ _ _ => by unfold osNames; split <;> infer_instance
  unfold walParked
  haveI : ∀ (O : List Ino) (g : SegG),
      Timeless (iprop(if g.ino ∈ O then iprop(emp) else segResP (L := L) g) : IProp GF) :=
    fun O g => by split <;> infer_instance
  haveI : ∀ (D : List (Ino × NameSet)) (c : Claim), Timeless (iprop(if ParkedClaim Ls D c then
      osNames (L := L) c.1 c.2.1 (DFrac.own (1 : Qp).half) c.2.2 else iprop(emp)) : IProp GF) :=
    fun D c => by split <;> infer_instance
  haveI := fun D => walOthersL_timeless (L := L) Ls D cl
  infer_instance

theorem walOsSpine_timeless (j : Ino) (cs : List GoString) (dq : DFrac) (j' : Ino) :
    Timeless (osSpine (L := L) j cs dq j') := by
  induction cs generalizing j with
  | nil => rw [osSpine_nil]; infer_instance
  | cons c cs ih =>
    rw [osSpine_cons]
    haveI := fun J => ih J
    haveI : ∀ (h : NamesH), Timeless (osNames (L := L) j (.only [c]) dq h) := fun _ => by
      unfold osNames; split <;> infer_instance
    infer_instance

instance walOsPathS_timeless (R : Roots) (p : GoString) (dq : DFrac) (j : Ino) :
    Timeless (osPathS (L := L) R p dq j) := by
  unfold osPathS
  haveI := walOsSpine_timeless (L := L)
  infer_instance

/-- The loans of name `nm` counted at index `k` of the registered names `Wn`: all at its first index
(`Wn.idxOf nm`), none at a later duplicate. -/
def shareLs (Wn : List GoString) (Lo : List (GoString × Qp)) (k : Nat) (nm : GoString) : Rat :=
  if Wn.idxOf nm = k then loanSum Lo nm else 0

/-- The first index of a registered name holds it. -/
theorem idxOf_getElem? {Wn : List GoString} {nm : GoString} (h : nm ∈ Wn) :
    Wn[Wn.idxOf nm]? = some nm := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

@[simp] theorem loanSum_nil (nm : GoString) : loanSum [] nm = 0 := rfl

@[simp] theorem shareLs_nil (Wn : List GoString) (k : Nat) (nm : GoString) : shareLs Wn [] k nm = 0 := by
  unfold shareLs; split <;> rfl

theorem loanSum_cons_eq (Lo : List (GoString × Qp)) (nm : GoString) (q : Qp) :
    loanSum ((nm, q) :: Lo) nm = q.val + loanSum Lo nm := by
  simp [loanSum, List.filter_cons]

theorem loanSum_cons_ne (Lo : List (GoString × Qp)) (nm nm' : GoString) (q : Qp) (h : nm' ≠ nm) :
    loanSum ((nm, q) :: Lo) nm' = loanSum Lo nm' := by
  simp [loanSum, List.filter_cons, Ne.symm h]

theorem loanSum_perm {Lo Lo' : List (GoString × Qp)} (h : Lo.Perm Lo') (nm : GoString) :
    loanSum Lo nm = loanSum Lo' nm := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    unfold loanSum at *; simp only [List.filter_cons]; split <;> simp_all
  | swap x y l =>
    unfold loanSum; simp only [List.filter_cons]; split <;> split <;> simp [Rat.add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem shareLs_perm (Wn : List GoString) {Lo Lo' : List (GoString × Qp)} (h : Lo.Perm Lo') (k : Nat)
    (nm : GoString) : shareLs Wn Lo k nm = shareLs Wn Lo' k nm := by
  unfold shareLs; rw [loanSum_perm h]

/-- A loan of `nm` changes no share but the one at `nm`'s first index. -/
theorem shareLs_cons_ne (Wn : List GoString) (Lo : List (GoString × Qp)) (nm nm' : GoString) (q : Qp)
    (k : Nat) (hk : Wn[k]? = some nm') (hne : k ≠ Wn.idxOf nm) :
    shareLs Wn ((nm, q) :: Lo) k nm' = shareLs Wn Lo k nm' := by
  unfold shareLs
  by_cases h : Wn.idxOf nm' = k
  · have e : nm' ≠ nm := by rintro rfl; exact hne h.symm
    rw [if_pos h, if_pos h, loanSum_cons_ne Lo nm nm' q e]
  · rw [if_neg h, if_neg h]

theorem shareLs_cons_eq (Wn : List GoString) (Lo : List (GoString × Qp)) (nm : GoString) (q : Qp) :
    shareLs Wn ((nm, q) :: Lo) (Wn.idxOf nm) nm = q.val + shareLs Wn Lo (Wn.idxOf nm) nm := by
  unfold shareLs; simp only [if_pos rfl]; exact loanSum_cons_eq Lo nm q

/-- Loans all of one name `nm` count nothing at a later index of `nm :: Wn`. -/
theorem shareLs_reg_tail (Wn : List GoString) (Lo : List (GoString × Qp)) (nm y : GoString) (k : Nat)
    (hLn : ∀ x ∈ Lo, x.1 = nm) : shareLs (nm :: Wn) Lo (k + 1) y = shareLs Wn [] k y := by
  rw [shareLs_nil]
  unfold shareLs
  by_cases hy : y = nm
  · subst hy; simp
  · split
    · unfold loanSum
      rw [List.filter_eq_nil_iff.2 (fun x hx => by
        simp only [decide_eq_true_eq]; rw [hLn x hx]; exact Ne.symm hy)]
      rfl
    · rfl

theorem shareLs_reg_head (Wn : List GoString) (Lo : List (GoString × Qp)) (nm : GoString) :
    shareLs (nm :: Wn) Lo 0 nm = loanSum Lo nm := by
  unfold shareLs; simp

/-- **A registered WAL name's claim, as the invariant keeps it** (G-spine; W1 log, thirteenth session):
a fraction `q` of the program's half of the claim `(jr, .only [nm], hn)` on the WAL's name alone (the
invariant holds its other half among its claims, `osClaims`), the name valid for the system calls
(`NameOk`), a WAL name, and holding the WAL's directory (`lay.j` of the layout named `nm`). The rest of
the program's half, `ls`, is lent out, in paths to the WAL's directory (the loans of `NmSt`, P6b fix A),
and returned before the lock token is: `Discard`, holding the free token, gets the half whole. -/
def nameShare (jr : Ino) (Ls : GMap GoString WalLay) (nm : GoString) (ls : Rat) : IProp GF :=
  iprop(∃ (q : Qp) (hn : NamesH), osNames (L := L) jr (.only [nm]) (DFrac.own q) hn ∗
    ⌜q.val + ls = ((1 : Qp).half).val ∧ NameOk nm ∧ walNameOk nm ∧
      ∀ dir lay, Ls !! dir = some lay → lay.nm = nm → hn.cur !! nm = some (.dir lay.j)⌝)

/-- **The WALs' name claims** (G-spine, framed; W1 log, thirteenth session). A path to a WAL directory
`dir = r/nm` is a spine through a fraction of a claim on `nm` alone (`osPathS_child`), so each WAL's name
is **registered** (in `Wn`): split out of the area claim into its own claim `(jr, .only [nm], hn)`, the
invariant's half among its claims, a fraction of the program's half here (`nameShare`), lent by halves
to whoever asks with the WAL's key (`walDirKey`: the handle's `walDirH`, the file pipeline,
`OpenDir(w.dir)`, `ReadDir(dir)`; `NameClaims.lean`), and never returned. Every present WAL is registered
but the one `Create` has committed and not yet registered (`o`: `walNamesAuth o`, the other half the lock
token's, `none`, or that `Create`'s, `some dir`; until it registers, `Create` holds the whole program
half, which its cleanup's rename needs). Each registered name is a present WAL's (`walSplitAuth Wn`: the
other half is `walAreaRes`'s, whose area claim holds every WAL name but these). And a fraction of the
area's spine, lent by halves with the name's: a handle keeps its path past the call that opened it,
whose caller gets its own spine back whole. Independent of the claims list (a step changing other
claims leaves it as it is). **The WAL being created is unnamed** (W4 session 4, `notes/wal-units/create.md`):
`o = some dir`'s WAL is not `named` in the real state `s` (`Create` registers before it names, and
`ReadAll`'s naming holds a handle's `walNamesFrag none`), so that the cleanup's rename of its name away
keeps its crash condition (`CrashTo`'s left disjunct). The loans out (`st.loans`) are of registered
names, each name's share short by their sum (`nameShare`'s `ls`). **The WAL being discarded** (`st.disc =
some dir`, P6b state C: `Discard`, holding the lock token's names fragment, has merged its name's claim back
into the area claim, until the parent's fsync removes its layout) is the one present WAL not registered;
no registration is pending meanwhile. -/
def walNamesRes (R : Roots) (jr : Ino) (r : GoString) (Ls : GMap GoString WalLay) (s : AbsDiskState) :
    IProp GF :=
  iprop(∃ (st : NmSt) (Wn : List GoString),
    walNamesAuthS (W := W) st ∗ walSplitAuth (W := W) Wn ∗
    ⌜(∀ nm ∈ Wn, ∃ dir lay, Ls !! dir = some lay ∧ lay.nm = nm) ∧
      ∀ dir lay, Ls !! dir = some lay → st.reg ≠ some dir → st.disc ≠ some dir → lay.nm ∈ Wn⌝ ∗
    ⌜∀ dir d, st.reg = some dir → s.wal !! dir = some d → d.named = false⌝ ∗
    ⌜(st.disc ≠ none → st.reg = none) ∧ ∀ x ∈ st.loans, x.1 ∈ Wn⌝ ∗
    (∃ q : Qp, osPathS (L := L) R r (DFrac.own q) jr) ∗
    [∗list] k ↦ nm ∈ Wn, nameShare (L := L) jr Ls nm (shareLs Wn st.loans k nm))

instance walNamesRes_timeless (R : Roots) (jr : Ino) (r : GoString) (Ls : GMap GoString WalLay)
    (s : AbsDiskState) :
    Timeless (walNamesRes (L := L) (W := W) R jr r Ls s) := by
  haveI : ∀ (j : Ino) (N : NameSet) (q : DFrac) (h : NamesH), Timeless (osNames (L := L) j N q h) :=
    fun _ _ _ _ => by unfold osNames; split <;> infer_instance
  haveI : ∀ nm ls, Timeless (nameShare (L := L) jr Ls nm ls) := fun _ _ => by
    unfold nameShare; infer_instance
  unfold walNamesRes; infer_instance

/-- **The WAL invariant's contents**, the real WAL state being `s`. -/
def walInvBody (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (s : AbsDiskState) : IProp GF :=
  iprop(∃ (Ls : GMap GoString WalLay) (cl : List Claim) (n : Nat) (F : GMap Ino SegFl),
    walGhost (W := W) s ∗ ⌜s.area = r⌝ ∗
    osClaims L (cl.map (fun c => (c, DFrac.own (1 : Qp).half))) ∗ osCommitLb (L := L) n ∗
    laysResF (L := L) F Ls ∗ ⌜WalsOk C Mr R jr s Ls cl n⌝ ∗ ⌜WalsCreateOk jr cl⌝ ∗
    (∃ CR, walCreatingAuth (W := W) CR ∗ ⌜CreatingOk jr cl CR⌝) ∗ walTailsRes (W := W) C Mr s Ls F ∗
    ⌜AbsentNone s jr cl n ∧ DirsAvoid R jr s⌝ ∗ ⌜WalsNamed Ls cl n⌝ ∗ walParked (L := L) (W := W) Ls cl F ∗
    (∃ K c, walDirKeysAuth (W := W) K ∗ walCutAuth (W := W) c ∗ ⌜DirKeysOk C Mr jr s Ls cl n K c⌝) ∗
    ⌜WalsAt jr Ls cl⌝ ∗ walNamesRes (L := L) (W := W) R jr r Ls s ∗
    ⌜WalsBounded s ∧ DirsRoots R s⌝)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
instance walInvBody_timeless (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (s : AbsDiskState) : Timeless (walInvBody (L := L) (W := W) C Mr R jr r s) := by
  haveI := walNamesRes_timeless (L := L) (W := W) R jr r
  haveI : ∀ (j : Ino) (N : NameSet) (q : DFrac) (h : NamesH), Timeless (osNames (L := L) j N q h) :=
    fun _ _ _ _ => by unfold osNames; split <;> infer_instance
  unfold walInvBody laysResF osClaims; infer_instance

/-- **Setting the locked ranges** (unit `locks`, session 5) inside the invariant's contents: to any `Lk'`
within the `unl`s of `s` (`walGhost_lksSet`). -/
theorem walInvBody_lksSet (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (s : AbsDiskState) (T : GMap GoString GName) (Lk Lk' : GMap GoString Nat) (h : LksOk s Lk') :
    ⊢ walInvBody (L := L) (W := W) C Mr R jr r s -∗ walTailsFrag (W := W) T Lk ==∗
      walInvBody (L := L) (W := W) C Mr R jr r s ∗ walTailsFrag (W := W) T Lk' := by
  iintro Hb Hf
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, Hrest⟩
  imod walGhost_lksSet s T Lk Lk' h $$ Hg Hf with ⟨Hg, Hf⟩
  imodintro
  iframe Hf
  iexists Ls, cl, n, F
  iframe

/-- **The WAL invariant** of the area `r`, the directory `jr` under the roots `R`: its contents, or,
once `walInv_crash` has taken them, the generation's `crashed` (Perennial's crash token,
`Perennial/GooseLang/CrashToken.lean`, which the crash adequacy theorem gives the crash obligation)
with the WAL's own crash token (`walCrashTok`, exclusive: the contents are taken once). A step of the
running generation holds `notCrashed` (in its state interpretation), which excludes the second
branch (`walInv_open`). -/
def walInv (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) : IProp GF :=
  iprop(⌜W.roots = R⌝ ∗ inv walN iprop((∃ s : AbsDiskState, walInvBody (L := L) (W := W) C Mr R jr r s) ∨
    (crashed (hC := L.goose_crashGS) ∗ walCrashTok (W := W))))

instance walInv_persistent (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) :
    Persistent (walInv (L := L) (W := W) C Mr R jr r) := by
  unfold walInv; infer_instance

/-- The ghost names' roots are the invariant's (the key of a handle's call permission,
`callKey W.roots dir`). -/
theorem walInv_roots (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString) :
    ⊢@{IProp GF} walInv (L := L) (W := W) C Mr R jr r -∗ ⌜W.roots = R⌝ := by
  unfold walInv
  iintro ⟨%h, -⟩
  ipureintro; exact h

/-- A share of a WAL directory's key, named by the area's roots, is one named by the ghost names'
(`walInv_roots`). -/
theorem walPerm_toW {R : Roots} (hWR : W.roots = R) (d : GoString) (q : Qp) :
    osCallPerm (L := L) (callKey R d) q ⊢ osCallPerm (L := L) (callKey W.roots d) q := by
  rw [hWR]

/-- The converse of `walPerm_toW`. -/
theorem walPerm_ofW {R : Roots} (hWR : W.roots = R) (d : GoString) (q : Qp) :
    osCallPerm (L := L) (callKey W.roots d) q ⊢ osCallPerm (L := L) (callKey R d) q := by
  rw [hWR]

/-- **Opening the WAL invariant while the generation runs**: with `notCrashed` (which a step of the
generation has, in its state interpretation), the invariant holds its contents; it is closed again
with contents. -/
theorem walInv_open (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (E : CoPset) (hE : ↑walN ⊆ E) :
    ⊢ walInv (L := L) (W := W) C Mr R jr r -∗ notCrashed (hC := L.goose_crashGS) ={E, E \ ↑walN}=∗
      (∃ s, walInvBody (L := L) (W := W) C Mr R jr r s) ∗ notCrashed (hC := L.goose_crashGS) ∗
      ((∃ s, walInvBody (L := L) (W := W) C Mr R jr r s) ={E \ ↑walN, E}=∗ True) := by
  iintro #Hinv Hnc
  unfold walInv
  icases Hinv with ⟨-, #Hinv⟩
  imod inv_acc (E := E) hE $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with (>Hb | ⟨>Hc, -⟩)
  · imodintro
    iframe Hb Hnc
    iintro Hb
    iapply Hclose
    inext; ileft; iexact Hb
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc

/-- **The metadata bound read off the invariant** (`WalsBounded`; `ReadAll`'s). -/
theorem walInvBody_bounded (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (s : AbsDiskState) :
    walInvBody (L := L) (W := W) C Mr R jr r s ⊢
      ⌜WalsBounded s⌝ ∗ walInvBody (L := L) (W := W) C Mr R jr r s := by
  iintro Hb
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, Har, Hcl, Hcm, Hlays, Hok, Hco, HCR, Htl, Hab, Hnm, Hpk, Hdk,
    HAt, Hnms, %Hbd⟩
  isplitr
  · ipureintro; exact Hbd.1
  iexists Ls, cl, n, F
  iframe
  ipureintro; exact Hbd

/-- A name's share under a change of layouts keeping every layout of its name's directory. -/
theorem nameShare_mono (jr : Ino) (Ls Ls' : GMap GoString WalLay) (nm : GoString) (ls : Rat)
    (h : ∀ dir lay', Ls' !! dir = some lay' → lay'.nm = nm → ∃ lay, Ls !! dir = some lay ∧
      lay.nm = nm ∧ lay.j = lay'.j) :
    nameShare (L := L) jr Ls nm ls ⊢ nameShare (L := L) jr Ls' nm ls := by
  unfold nameShare
  iintro ⟨%q, %hn, H, %hf⟩
  iexists q, hn
  iframe H
  ipureintro
  refine ⟨hf.1, hf.2.1, hf.2.2.1, fun dir lay' hl' he => ?_⟩
  obtain ⟨lay, hl, hnm, hj⟩ := h dir lay' hl' he
  rw [← hj]; exact hf.2.2.2 dir lay hl hnm

/-- **A new WAL, committed by `Create`** (its rename; the lock taken, `walNamesFrag none`): its name not
yet registered (the pending registration set to `dir`, until `Create` registers it); no other layout has
its name. -/
theorem walNamesRes_addWal (R : Roots) (jr : Ino) (r : GoString) (Ls : GMap GoString WalLay)
    (s s' : AbsDiskState) (dir : GoString) (lay : WalLay) (hLd : Ls !! dir = none)
    (hnew : ∀ dir' lay', Ls !! dir' = some lay' → lay'.nm ≠ lay.nm)
    (hs' : ∀ d, s'.wal !! dir = some d → d.named = false) :
    ⊢ walNamesRes (L := L) (W := W) R jr r Ls s -∗ walNamesFrag (W := W) none ==∗
      walNamesRes (L := L) (W := W) R jr r (<[dir := lay]> Ls) s' ∗ walNamesFrag (W := W) (some dir) := by
  unfold walNamesRes walNamesFrag
  iintro ⟨%o, %Wn, Ha, Hs, %hf, -, %hst, Hsp, Hl⟩ Hf
  icases walNamesS_agree (W := W) o _ $$ Ha Hf with %ho
  subst ho
  imod walNamesS_set (W := W) _ _ ⟨some dir, none, []⟩ $$ Ha Hf with ⟨Ha, Hf⟩
  imodintro
  iframe Hf
  iexists ⟨some dir, none, []⟩, Wn
  iframe Ha Hs Hsp
  isplitr
  · ipureintro
    refine ⟨fun nm hm => ?_, fun dir' l hl' ho _ => ?_⟩
    · obtain ⟨d', l, hl', rfl⟩ := hf.1 nm hm
      have e : d' ≠ dir := by rintro rfl; rw [hLd] at hl'; cases hl'
      exact ⟨d', l, by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hl', rfl⟩
    · have e : dir' ≠ dir := fun e => ho (by rw [e])
      rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hl'
      exact hf.2 dir' l hl' (by simp) (by simp)
  isplitr
  · ipureintro
    intro dir' d ho hd
    cases ho
    exact hs' d hd
  isplitr
  · ipureintro; exact ⟨fun h => absurd rfl h, by simp⟩
  iapply BigSepL.bigSepL_mono (fun {k nm} hk => ?_) $$ Hl
  refine nameShare_mono jr Ls _ nm _ (fun d' l' hl' he => ?_)
  by_cases e : d' = dir
  · subst e
    rw [GMap.lookup_insert_eq] at hl'; cases hl'
    obtain ⟨d2, l2, hl2, hn2⟩ := hf.1 nm (List.mem_of_getElem? hk)
    exact absurd (hn2.trans he.symm) (hnew d2 l2 hl2)
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hl'
    exact ⟨l', hl', he, rfl⟩

/-- **`walNamesRes` with a layout replaced by one of the same name and directory** (the tail's steps,
a cut). -/
theorem walNamesRes_insert (R : Roots) (jr : Ino) (r : GoString) (Ls : GMap GoString WalLay)
    (dir : GoString) (lay lay' : WalLay) (hl : Ls !! dir = some lay)
    (hnm : lay'.nm = lay.nm) (hj : lay'.j = lay.j) {s : AbsDiskState} :
    walNamesRes (L := L) (W := W) R jr r Ls s ⊢
      walNamesRes (L := L) (W := W) R jr r (<[dir := lay']> Ls) s := by
  unfold walNamesRes
  iintro ⟨%o, %Wn, Ha, Hs, %hf, Hun, Hst, Hsp, Hl⟩
  iexists o, Wn
  iframe Ha Hs Hsp Hun Hst
  isplitr
  · ipureintro
    refine ⟨fun nm hm => ?_, fun dir' l hl' ho hd => ?_⟩
    · obtain ⟨d', l, hl', rfl⟩ := hf.1 nm hm
      by_cases e : d' = dir
      · subst e; rw [hl] at hl'; cases hl'
        exact ⟨d', lay', GMap.lookup_insert_eq _ _ _, hnm⟩
      · exact ⟨d', l, by rw [GMap.lookup_insert_ne _ _ (Ne.symm e)]; exact hl', rfl⟩
    · by_cases e : dir' = dir
      · subst e; rw [GMap.lookup_insert_eq] at hl'; cases hl'
        rw [hnm]; exact hf.2 dir' lay hl ho hd
      · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hl'
        exact hf.2 dir' l hl' ho hd
  iapply BigSepL.bigSepL_mono_of_forall (fun {k nm} => ?_) $$ Hl
  refine nameShare_mono jr Ls _ nm _ (fun d' l' hl' he => ?_)
  by_cases e : d' = dir
  · subst e
    rw [GMap.lookup_insert_eq] at hl'; cases hl'
    exact ⟨lay, hl, hnm ▸ he, hj.symm⟩
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hl'
    exact ⟨l', hl', he, rfl⟩

/-- `s'` names no WAL that `s` does not (`walNamesRes_congr`'s premise). -/
def NamedSub (s' s : AbsDiskState) : Prop :=
  ∀ dir d', s'.wal !! dir = some d' → d'.named = true → ∃ d, s.wal !! dir = some d ∧ d.named = true

theorem namedSub_upd (s : AbsDiskState) (dir : GoString) (f : WalDur → WalDur)
    (hf : ∀ d, (f d).named = d.named) : NamedSub (absDiskUpd s dir f) s := by
  intro dir' d' hd' hn
  unfold absDiskUpd at hd'
  cases hs : s.wal !! dir with
  | none => rw [hs] at hd'; exact ⟨d', hd', hn⟩
  | some d =>
    rw [hs] at hd'
    by_cases e : dir' = dir
    · subst e
      simp only [GMap.lookup_insert_eq, Option.some.injEq] at hd'
      subst hd'
      exact ⟨d, hs, by rw [← hf d]; exact hn⟩
    · simp only [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hd'
      exact ⟨d', hd', hn⟩

theorem namedSub_ins (s : AbsDiskState) (dir : GoString) (d d' : WalDur) (hd : s.wal !! dir = some d)
    (hn : d'.named = d.named) : NamedSub { s with wal := <[dir := d']> s.wal } s := by
  intro dir' d2 hd2 hn2
  by_cases e : dir' = dir
  · subst e
    simp only [GMap.lookup_insert_eq, Option.some.injEq] at hd2
    subst hd2
    exact ⟨d, hd, by rw [← hn]; exact hn2⟩
  · simp only [GMap.lookup_insert_ne _ _ (Ne.symm e)] at hd2
    exact ⟨d2, hd2, hn2⟩

/-- **`walNamesRes` over another real state naming no WAL that `s` does not.** -/
theorem walNamesRes_congr (R : Roots) (jr : Ino) (r : GoString) (Ls : GMap GoString WalLay)
    (s s' : AbsDiskState)
    (hs : ∀ dir d', s'.wal !! dir = some d' → d'.named = true →
      ∃ d, s.wal !! dir = some d ∧ d.named = true) :
    walNamesRes (L := L) (W := W) R jr r Ls s ⊢ walNamesRes (L := L) (W := W) R jr r Ls s' := by
  unfold walNamesRes
  iintro ⟨%o, %Wn, Ha, Hs, %hf, %hun, Hst, Hsp, Hl⟩
  iexists o, Wn
  iframe Ha Hs Hsp Hl Hst
  isplitr
  · ipureintro; exact hf
  ipureintro
  intro dir d' ho hd'
  cases hn : d'.named
  · rfl
  · obtain ⟨d, hd, hdn⟩ := hs dir d' hd' hn
    rw [hun dir d ho hd] at hdn; cases hdn

/-- **`walNamesRes` over any real state, with no registration pending** (`walNamesFragS ⟨none, none,
L⟩`, loans `L` out: the naming steps, whose caller has registered its WAL's name). -/
theorem walNamesRes_noneL (R : Roots) (jr : Ino) (r : GoString) (Ls : GMap GoString WalLay)
    (s s' : AbsDiskState) (Lo : List (GoString × Qp)) :
    ⊢ walNamesRes (L := L) (W := W) R jr r Ls s -∗ walNamesFragS (W := W) ⟨none, none, Lo⟩ -∗
      walNamesRes (L := L) (W := W) R jr r Ls s' ∗ walNamesFragS (W := W) ⟨none, none, Lo⟩ := by
  unfold walNamesRes
  iintro ⟨%o, %Wn, Ha, Hs, %hf, -, Hst, Hsp, Hl⟩ Hf
  icases walNamesS_agree (W := W) o _ $$ Ha Hf with %ho
  subst ho
  iframe Hf
  iexists ⟨none, none, Lo⟩, Wn
  iframe Ha Hs Hsp Hl Hst
  isplitr
  · ipureintro; exact hf
  ipureintro
  intro dir d ho; cases ho

/-- `walNamesRes_noneL` with no loan out (`walNamesFrag none`). -/
theorem walNamesRes_none (R : Roots) (jr : Ino) (r : GoString) (Ls : GMap GoString WalLay)
    (s s' : AbsDiskState) :
    ⊢ walNamesRes (L := L) (W := W) R jr r Ls s -∗ walNamesFrag (W := W) none -∗
      walNamesRes (L := L) (W := W) R jr r Ls s' ∗ walNamesFrag (W := W) none :=
  walNamesRes_noneL R jr r Ls s s' []

/-- **The WAL being created is unnamed** (`walNamesRes`'s fact, with `Create`'s `walNamesFrag (some
dir)`). -/
theorem walNamesRes_unnamed (R : Roots) (jr : Ino) (r : GoString) (Ls : GMap GoString WalLay)
    (s : AbsDiskState) (dir : GoString) :
    ⊢ walNamesRes (L := L) (W := W) R jr r Ls s -∗ walNamesFrag (W := W) (some dir) -∗
      ⌜∀ d, s.wal !! dir = some d → d.named = false⌝ ∗
      walNamesRes (L := L) (W := W) R jr r Ls s ∗ walNamesFrag (W := W) (some dir) := by
  unfold walNamesRes walNamesFrag
  iintro ⟨%o, %Wn, Ha, Hs, %hf, %hun, Hst, Hsp, Hl⟩ Hf
  icases walNamesS_agree (W := W) o _ $$ Ha Hf with %ho
  subst ho
  iframe Hf
  isplitr
  · ipureintro; exact fun d hd => hun dir d rfl hd
  iexists ⟨some dir, none, []⟩, Wn
  iframe Ha Hs Hsp Hl Hst
  isplitr
  · ipureintro; exact hf
  ipureintro; exact hun

end inv

end WalFs
end EtcdGrove
end Perennial

end
