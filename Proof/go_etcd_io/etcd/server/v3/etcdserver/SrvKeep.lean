/- Lean-first (no Rocq counterpart).

# The server's keep vocabulary (etcd-dist B4, D-B4-4; `notes/etcd-dist-b4.md`, §9)

What a member's run keeps for a machine crash, at the server's level: the run's names (`SrvKN`), the
durable paths (`osSpineDur`, `osPathDur`), raft's durability (`srvDurKeep`), the WAL area (`srvWalKeep`), the
snapshot directory's invariant (`srvSnapKeepK`) and the names' pure facts (`srvKNOk`). Moved, names and
bodies verbatim, from the member's crash law (`examples/etcd/dist/crash/MemberCrash.lean`, where they were
`memberCrash.MemberKN`, `osSpineDur`, `osPathDur`, `memberDurKeep`, `memberWalKeep`, `memberSnapKeep` and
`memberKeepR`'s pure row), so that the server's crash-aware specs can name them; and the keep slot
(`SrvKeepPh`, `srvKeepPh`, the key `SrvKeepKey` with `srvKeyF`/`srvKeyR`, `srvKeepAt`, `srvKeepInv`), as §9
revised by Revision 1 (§R1.3) specifies. Definitions only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Spec.go_etcd_io.raft.v3.Api
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Inv
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.UnsavedDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.FileDur
public import GooseLang.Ext.Fs.CrashTok
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.DGhostVar
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.DbKeep
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvNew

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs backend

-- `osSpineDur`/`osPathDur` (durable paths) moved to `InvCrashImage.lean` (B4-R, 2026-12-05).

/-- (hF0e Q3, #84 7469581521) The type of a witness's open-fixed key. (hNS H7, N4 T4 rev. 2: moved above `dataDbRow`, whose arm `dbOpenF` names it.) -/
abbrev SrvOpenKeyT : Type :=
  (Loc × (GName × GName × Nat × (GName × GName × GName × GName)) × List w8 × GName) × w64 × Ino × Ino × Ino

/-! ## Raft's durability and the WAL area -/

section durDefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **What the member keeps of its raft durability across a crash** (D-T7-3): T2's crash-aware
invariant, its crash tokens (the invariant's and the node's arm's), and the graceful stop's token,
which the member never spends (it never stops its server), so T2's stop case is refuted. -/
def srvDurKeep (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF) : IProp GF :=
  letI := srvStor (GF := GF) γn
  iprop(rnDurInvK γn id νk h ∗ token νk.tk ∗ nodeCrashTok γn.cl id νk.x ∗ token νk.ν.stop)

/-- **What the member keeps of its WAL area across a crash**: the area's invariant at the WAL names
`h.W` (`walInv`, at the server's codec and marshaller) with its crash token, and the shared mode's
invariant at the roots `h.R` (over `h`'s file system instances). -/
def srvWalKeep (h : WalH GF) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop(WalFs.walInv (W := h.W) walCodec walSrvMr h.R h.jr h.r ∗ WalFs.walCrashTok (W := h.W) ∗
    Fs.osSharedInv h.R)

/-- (B4 S16, 2026-12-04, `notes/etcd-crash-b4.md` S16, gap 2) **A WAL `Create` wrote and nothing saved to**, as
`walAreaBlankA`'s `walFilesR _ id cid walFresh []` needs it after a crash: the empty history, nothing purged, a
server's metadata, sized (`walDiskAt_crash_blank_keep` keeps all four: an image of `[]` is `[]`). -/
def walNoSaveD (d : WalDur) : Prop :=
  d.H = [] ∧ d.cut = 0 ∧ (∃ id cid : w64, d.metadata = walMetaEnc id cid) ∧ d.sized = true ∧ d.pur = 0

/-- (Ledger 2026-12-12) **`walNoSaveD` up to `Save`s of nothing**: no record written but `Create`'s (`walNzH d.H = []`,
`wal.go:1501-1504`). What area D's files (`walRepC`'s `made md [] 0` arm 2, `walFilesZ`) and the fresh phase's
views of them (`walRestDN_view`, the discard window `walPhC_win`, `walFreshPin`) state (I-W). -/
def walNoWriteD (d : WalDur) : Prop :=
  WalFs.walNzH d.H = [] ∧ d.cut = 0 ∧ (∃ id cid : w64, d.metadata = walMetaEnc id cid) ∧ d.sized = true ∧ d.pur = 0

theorem walNoSaveD.toW {d : WalDur} (h : walNoSaveD d) : walNoWriteD d :=
  ⟨by rw [h.1]; rfl, h.2⟩

/-- (hNS H4 (4b), 2026-12-08; Q-D) `walNoSaveF`'s first arm: the directory's disk fragment. -/
def walNoSaveF0 (h : WalH GF) (blank : Bool) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
  iprop(∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI (W := h.W) h.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗
    (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i) ∗ (⌜o = none ∧ blank = false⌝ ∨
    (⌜o.isSome ∧ blank = true ∧ ∀ d, o = some d → d.named = true⌝ ∗ WalFs.walNamed (W := h.W) h.dir i) ∨
    ⌜blank = false⌝))

/-- (hNS H7, (d)+F1 amendment (α), 2026-12-09, coordinator-E #84 7542444690) `walNoSaveF0`'s body at the incarnation
`i` and state `o` (the row's state ghost `γw` records them, `walNoSaveR`). (hNS H7, G-C1; ledger "hNS H7 G-C1") Its
`walNamed` arm records the state named (`d.named`): a view only bounds the real WAL from below, so `walNamed` alone does
not refute `Exist`'s `false` on an unnamed view; dist's allocation raises the view (`WalFs.walDirIsI_raiseNamed`). -/
def walNoSaveF0I (h : WalH GF) (blank : Bool) (i : Nat) (o : Option WalDur) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop(WalFs.walDirIsI (W := h.W) h.dir i o ∗ ⌜∀ d, o = some d → walNoSaveD d⌝ ∗
    (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i) ∗ (⌜o = none ∧ blank = false⌝ ∨
    (⌜o.isSome ∧ blank = true ∧ ∀ d, o = some d → d.named = true⌝ ∗ WalFs.walNamed (W := h.W) h.dir i) ∨
    ⌜blank = false⌝))

theorem walNoSaveF0_iff (h : WalH GF) (blank : Bool) :
    walNoSaveF0 h blank ⊣⊢ ∃ i o, walNoSaveF0I h blank i o := by
  unfold walNoSaveF0 walNoSaveF0I
  constructor <;> iintro H <;> iexact H

/-- (hNS H7, (α)) **The WAL row's state**, which the row's state ghost `γw` holds (half the row's, half code's): the
directory's incarnation and state while the row holds them (`own`), or the lend's name while lent (`lent`). -/
inductive WalRowSt | own (i : Nat) (o : Option WalDur) | lent (γl : GName)

instance WalRowSt.countable : Pos.Countable WalRowSt :=
  .ofInjective (fun
      | .own i o => Pos.Countable.encode ((0 : Nat), i, o, (0 : GName))
      | .lent γl => Pos.Countable.encode ((1 : Nat), (0 : Nat), (none : Option WalDur), γl))
    (by rintro (⟨a, b⟩ | a) (⟨c, d⟩ | c) h <;> have h := Pos.encode_inj h <;> simp_all)

/-- (hNS H4 (4b), 2026-12-08; Q-D, etcd-grove-03 #84 7471796484) `walNoSaveF`'s second arm: the opened WAL `h` at
`Create`'s history `[]`. -/
def walNoSaveF1 (h : WalH GF) (blank : Bool) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
  iprop(walHistH h [] true ∗ WalFs.walCleanI (W := h.W) h.dir h.γ.inc ∗
    ⌜blank = true ∧ ∃ id cid : w64, h.md = walMetaEnc id cid⌝)

/-- (hNS H7, F1; ledger "hNS H7 (d) + F1", amendments (l) and (o): coordinator-E #84 7541023627, 7541139073,
7541221981) The namespace of the WAL row's lend, disjoint from the slot's `srvKeepN`, so that the lend can be cancelled
inside a slot open. -/
def walLentN : Namespace := nroot.@"srvWalLent"

/-- (hNS H7, F1) **The lent WAL row's content**: the WAL directory's disk fragment as `walNoSaveF0` holds it (without
its `blank` tie, which the lent arm states), or, once the lend is cancelled, the whole token. (hNS H7, (d)+F1 amendment
(α), coordinator-E #84 7542444690) With half of the lend's state ghost `γs` at the content's incarnation and state
(code holds the other half), so that code's plain update and its next crash-aware one see the same state. -/
def walLentI (h : WalH GF) (γl γs : GName) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
  iprop((∃ (i : Nat) (o : Option WalDur), WalFs.walDirIsI (W := h.W) h.dir i o ∗
      ⌜∀ d, o = some d → walNoSaveD d⌝ ∗ (⌜o = none⌝ ∨ WalFs.walCleanI (W := h.W) h.dir i) ∗
      ghostVar γs (1 : Qp).half (i, o)) ∨
    dghostVar γl (DFrac.own 1) ())

/-- (hNS H7, F1) **The WAL row lent** to code's plain AUs (`wal.Discard`'s first, `wal.Create`'s rename): half the
token, the other half code's, and the invariant holding the directory's fragment until both halves cancel the lend. -/
def walLentF (h : WalH GF) (γl γs : GName) : IProp GF :=
  iprop(dghostVar γl (DFrac.own (1 : Qp).half) () ∗ inv walLentN (walLentI h γl γs))


/-- (hNS H7, F1) The lend's whole token excludes a half. -/
theorem walLent_tok_excl (γl : GName) :
    ⊢ dghostVar (GF := GF) γl (DFrac.own 1) () -∗ dghostVar γl (DFrac.own (1 : Qp).half) () -∗ False := by
  iintro H1 H2
  ihave %H := dghostVar_valid_2 γl () (.own 1) () (.own (1 : Qp).half) $$ H1 H2
  exfalso
  have := DFrac.valid_own_op H.1
  simp at this

/-- (B4 S4, 2026-12-04, `notes/etcd-crash-b4.md` §6, route 3) **No save yet in the WAL directory `h.dir`** (a first
start's slot row before `newRaftNode`): the directory's disk fragment at some incarnation, holding no WAL or a blank
one (`walBlank`: `Create`'s records, nothing a `Save` wrote), before `wal.Create` and while `Discard` runs; or the
opened WAL `h` at `Create`'s history `[]` (between `Create` and `newRaftNode`, which moves the WAL into raft's
durability with the slot's phase). The crash law reads the next generation's WAL area off it
(`walAbsent_crash_keep`, `walDiskAt_crash_blank_keep`). (B4 S10, 2026-12-04, `notes/etcd-crash-b4.md` §10.3) The flag
`blank`, which the data row (`dataKeepF`) shares: true whenever a WAL may be in the directory, so that the data
directory then holds a blank start's leftovers (`dataLeft _ true`). (B4 S16, 2026-12-04, gap 2) A WAL in the
directory is one `Create` wrote with nothing saved (`walNoSaveD`, in place of `walBlank`), and the opened WAL's
metadata a server's (`walMetaEnc`), so that the crash law finds `walAreaBlankA`'s facts. (B4 S17, 2026-12-04,
WN-1 Q4) A WAL in the directory with `blank = true` is named (`walNamed`, the source of case (B)'s after a crash:
`walCrash` keeps `named`); with `blank = false` (the unnamed arm: `Create` between its rename and its success, or its
error-after-rename arm) it need not be, and the crash law finds case (C)'s `walAreaUnnamedA`: the data row's `blank`
flips at `Create`'s success, not at its rename. (B4 S20, 2026-12-04, the pairing gap) No WAL in the directory only with
`blank = false`: before `Create`, and after `Discard`'s rename, which runs after `removeBackendDurably` (`db` gone
durably), so that the flag flips back to false there (and the named arm holds a WAL); a crash then finds a fresh
WAL area only beside `dataLeft _ false`, as `memberAreasLeft` pairs them. (B4 S20) And the area root's durability
(`dirDurable h.r`, persistent, from the area at the slot's allocation), which the crash keeps
(`dirDurable_crash_keep`) for the next generation's area. (`hNT`, WT-1's route (1), 2026-12-05, etcd-grove-03 #50
7436806235) A WAL in the directory has its incarnation recorded clean (`walCleanI`: `wal.Create.spec`'s post, and
across a crash `walDiskAt_crash_clean_named_keep`), so that the crash law finds the never-torn wand at the new
generation (`memberFirst_walCrash`). (hNS H4 (4b), 2026-12-08) The two arms
are `walNoSaveF0`, `walNoSaveF1`, each with the old arm's text; the meaning is unchanged. (hNS H7, F1, ledger (o)'s
correction, proof-internal) The third arm: the WAL row lent (`walLentF`), at `blank = false`. -/
def walNoSaveF (h : WalH GF) (blank : Bool) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
  iprop(WalFs.dirDurable (W := h.W) h.r ∗ (walNoSaveF0 h blank ∨ walNoSaveF1 h blank ∨
    (⌜blank = false⌝ ∗ ∃ γl γs, walLentF h γl γs)))

/-- (hNS H4 (4b), 2026-12-08; Q-D) **The slot row's form of `walNoSaveF`** (`srvKeepAt`'s `.first false`): the opened
arm `walNoSaveF1` at `e ∧ blank` (put there by `bootstrapContractK`'s `blank` flip at `wal.Create`'s success; the
row's `γc` tie makes it the only possible arm there), else `walNoSaveF0`, or (hNS H7, F1, ledger (l)/(o), coordinator-E
#84 7541221981) at `blank = false` the row lent (`walLentF`). (hNS H7, (d)+F1 amendment (α), coordinator-E #84
7542444690) With half of the row's state ghost `γw` (the key's `k.γw`; code holds the other half): the arm `walNoSaveF0`'s
incarnation and state, or the lend's name. -/
def walNoSaveR (h : WalH GF) (blank e : Bool) (γw : GName) : IProp GF := letI := h.ext; letI := h.semOk; letI := h.has
  iprop(WalFs.dirDurable (W := h.W) h.r ∗
    if e && blank then walNoSaveF1 h blank else
      ((∃ i o, walNoSaveF0I h blank i o ∗ ghostVar γw (1 : Qp).half (WalRowSt.own i o)) ∨
       (⌜blank = false⌝ ∗ ∃ γl γs, walLentF h γl γs ∗ ghostVar γw (1 : Qp).half (WalRowSt.lent γl))))

theorem walNoSaveR_F (h : WalH GF) (blank e : Bool) (γw : GName) :
    walNoSaveR h blank e γw ⊢ walNoSaveF h blank := by
  unfold walNoSaveR walNoSaveF
  cases (e && blank)
  · simp only [Bool.false_eq_true, ite_false]
    iintro ⟨#Hd, (⟨%i, %o, H, -⟩ | ⟨%hb, %γl, %γs, H, -⟩)⟩
    · iframe Hd
      ileft; iapply (walNoSaveF0_iff h blank).2; iexists i, o; iexact H
    · iframe Hd
      iright; iright; isplitr
      · ipureintro; exact hb
      iexists γl, γs; iexact H
  · simp only [ite_true]
    iintro ⟨#Hd, H⟩
    iframe Hd
    iright; ileft; iexact H

/-- (hNS H7, N2 B2, 2026-12-08; etcd-grove-03 #84 7516156641) **A directory's claims in the slot's row**: on all its
names (`whole`), or split at the name `x` (`(j, .only [x])` and `(j, .except [x])`), so that a spine can run through
`x` while the row is live. -/
inductive DirCl | whole (h : NamesH) | split (x : GoString) (h1 h2 : NamesH)

/-- The name `b`'s entry after a crash keeping `K`, from the claim that holds `b`. -/
def DirCl.val (j : Ino) (K : Nat → Prop) : DirCl → GoString → Option Fs.Node
  | .whole h, b => h.valAfter j K b
  | .split x h1 h2, b => if b = x then h1.valAfter j K b else h2.valAfter j K b

/-- The claims' histories. -/
def DirCl.hs : DirCl → List NamesH | .whole h => [h] | .split _ h1 h2 => [h1, h2]

/-- The claims, as name sets with their histories. -/
def DirCl.claims (_j : Ino) : DirCl → List (NameSet × NamesH)
  | .whole h => [(.except [], h)] | .split x h1 h2 => [(.only [x], h1), (.except [x], h2)]

/-- (hNS H7, T4 rev. 4) For the data row's state ghost `γdr` (`dataKeepF`). -/
instance DirCl.countable : Pos.Countable DirCl :=
  .ofInjective (fun
      | .whole h => Pos.Countable.encode ((0 : Nat), (default : GoString), h, h)
      | .split x h1 h2 => Pos.Countable.encode ((1 : Nat), x, h1, h2))
    (by rintro (⟨a⟩ | ⟨a, b, c⟩) (⟨d⟩ | ⟨d, e, f⟩) h <;> have h := Pos.encode_inj h <;> simp_all)

/-- (B4 S9, 2026-12-04, `notes/etcd-crash-b4.md` §7 option (b)) **The data directory's claims below the directory
`jd`**: the member directory `jm`'s claim and, below it, the snapshot directory `js`'s, each once the first start made
the directory (a claim on a directory's names exists from its `Mkdir` on). (hNS H7, N2 B2) `jm`'s claims a `DirCl`
(`js` stays whole: nothing runs a spine below it). -/
abbrev DataSub := Option (Ino × DirCl × Option (Ino × NamesH))

/-- (hNS H7, G-S7c (a), coordinator-E #84 7551321537; `notes/specs-only/ledger.md`) **The data row's snapshot-directory
claim has written only `.touch`**: at a state `(jd, cd, ms, Dd)` of the data row's state ghost `γdr`, every logged
entry of the snapshot directory `js`'s claim writes no name but `.touch`. Code's pure fact on its `γdr` half at the
first start's contract (true at allocation: `memberLeft0`'s `hs.ents = []`); step 7 bounds `db`'s crash outcome with it
when `bootstrapSnapshot` found the directory (`sn = some`; at `sn = none`, its post's C1 (a) bound instead). -/
def dataJsTouchOnly (x : Ino × DirCl × DataSub × bbolt.Data) : Prop :=
  ∀ (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH), x.2.2.1 = some (jm, cm, some (js, hs)) →
    ∀ xe ∈ hs.ents, ∀ b, b ≠ go!".touch" → xe.2.1.op.Writes js b → False

/-- `dataJsTouchOnly` from a snapshot claim with no logged entry (allocation). -/
theorem dataJsTouchOnly_of_nil (x : Ino × DirCl × DataSub × bbolt.Data)
    (h : ∀ (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH), x.2.2.1 = some (jm, cm, some (js, hs)) → hs.ents = []) :
    dataJsTouchOnly x := by
  intro jm cm js hs hx xe hxe
  rw [h jm cm js hs hx] at hxe
  cases hxe

/-- The histories of the data directory's claims (`jd`'s, then those of `DataSub`). -/
def dataHs (cd : DirCl) : DataSub → List NamesH
  | none => cd.hs
  | some (_, cm, none) => cd.hs ++ cm.hs
  | some (_, cm, some (_, hs)) => cd.hs ++ cm.hs ++ [hs]

/-- The probe name `.touch` of a directory, as the entries `v` have it: nothing, or a regular file. -/
def touchP (v : GoString → Option Fs.Node) : Prop :=
  v go!".touch" = none ∨ ∃ i, v go!".touch" = some (.file i)

/-- (B4 S9) **A first start's leftovers' names in the data directory, as a crash keeping the entries `K` of the claims'
histories finds them** (`dataLeft`'s, `memberLeft`'s and `snapLeft`'s name shapes, at `valAfter K`): only `.touch`
(nothing or a file) and `member`; `member` absent only when `blank` is false, else the directory `jm`, whose names
are only `.touch` and `snap`; `snap` absent only when `blank` is false, else the directory `js`, whose names are only
`.touch` and `db` (nothing or a file), and none a directory. -/
def dataLeftP (jd : Ino) (cd : DirCl) (ms : DataSub) (blank : Bool) (K : Nat → Prop) : Prop :=
  (∀ b, (cd.val jd K b).isSome → b ∈ [go!".touch", go!"member"]) ∧ touchP (cd.val jd K) ∧
  ((cd.val jd K go!"member" = none ∧ blank = false) ∨
   ∃ jm cm ss, ms = some (jm, cm, ss) ∧ cd.val jd K go!"member" = some (.dir jm) ∧
    (∀ b, (cm.val jm K b).isSome → b ∈ [go!".touch", go!"snap"]) ∧ touchP (cm.val jm K) ∧
    ((cm.val jm K go!"snap" = none ∧ blank = false) ∨
     ∃ js hs, ss = some (js, hs) ∧ cm.val jm K go!"snap" = some (.dir js) ∧
      (∀ b, (hs.valAfter js K b).isSome → b ∈ [go!".touch", go!"db"]) ∧ touchP (hs.valAfter js K) ∧
      (hs.valAfter js K go!"db" = none ∨ ∃ i, hs.valAfter js K go!"db" = some (.file i)) ∧
      ∀ b J', (NameSet.except snap.snapDirNames).Mem b → hs.valAfter js K b ≠ some (.dir J')))

/-- (B4 S9) **The data directory's claims in a shape true at every crash point of their histories** (`dataLeftH`):
every crash keeping the claims' entries below the committed bound `n` finds the names of a first start's leftovers
(`dataLeftP`), so a crash at any prefix of the first start's steps leaves `dataLeft`'s names. -/
def dataLeftH (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (blank : Bool) : Prop :=
  ∀ K : Nat → Prop, (∀ c ∈ dataHs cd ms, ∀ y e E, (y, e, E) ∈ c.ents → y < n → K y) → dataLeftP jd cd ms blank K

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- (hNS H7, N2 B2) **A directory's claims** at the fraction `q`. -/
def DirCl.own (j : Ino) (q : Qp) (c : DirCl) : IProp GF :=
  [∗list] p ∈ c.claims j, osNames j p.1 (DFrac.own q) p.2

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- (hNS H7, N2 B2) A whole directory's claims are its one claim. -/
theorem DirCl.own_whole (j : Ino) (q : Qp) (h : NamesH) :
    DirCl.own (GF := GF) j q (.whole h) ⊣⊢ osNames j (.except []) (DFrac.own q) h := by
  unfold DirCl.own DirCl.claims
  exact BigSepL.bigSepL_singleton

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- (B4 S10) **The claims of `DataSub`**, each at the fraction `q`. (hNS H7, N2 B2) `jm`'s as a `DirCl`. -/
def dataSubClaims (q : Qp) (ms : DataSub) : IProp GF :=
  match ms with
  | none => iprop(True)
  | some (jm, cm, none) => cm.own jm q
  | some (jm, cm, some (js, hs)) =>
      iprop(cm.own jm q ∗ osNames js (.except []) (DFrac.own q) hs)

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- (B4 S24, 2026-12-04, etcd-grove-03's decision 1) **The claims of `DataSub` at the backend flag `e`**: before the
backend's move (`e = false`), `dataSubClaims`; from it on (`e = true`), the snapshot directory `js`'s claim leaves out
the name `db`, which the backend's keep holds from then on (`KeepB`'s `srvDbName`: `osNames js (.only ["db"])`), so the
slot's two claims on `js` are disjoint. -/
def dataSubRow (e : Bool) (q : Qp) (ms : DataSub) : IProp GF :=
  match e with
  | false => dataSubClaims q ms
  | true =>
    match ms with
    | some (jm, cm, some (js, hs)) =>
        iprop(cm.own jm q ∗ osNames js (.except [go!"db"]) (DFrac.own q) hs)
    | _ => dataSubClaims q ms

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
theorem dataSubRow_false (q : Qp) (ms : DataSub) :
    dataSubRow (GF := GF) false q ms = dataSubClaims q ms := rfl

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- (hNS H7, N4 T4 rev. 2, 2026-12-08; etcd-grove-03 #84 7515997593) (O4) **A crash's file under the payload, with
`γc` pending, is a first start's leftover at `blank = false`**: at any new generation `L'`, the file a crash of the
open's record leaves (`bbolt.fileHoldsMDurCI`, at one of the record's data `Dl`, `Dn`) with the payload `KB Dl Dn` and
`γc` pending is `dbLeftK … false` (hNS H7, N4 (d): `dbLeft` without its interrupted-`init` arm, which
`dbLeftAt` takes). -/
def srvOpenLeftLaw (KB : Data → Data → IProp GF) (γc : GName) : IProp GF :=
  iprop(□ ∀ (L' : GooseLocalGS GF) (i : Ino) (Dl Dn D' : Data), ⌜D' = Dl ∨ D' = Dn⌝ -∗ KB Dl Dn -∗
    dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗
    bbolt.fileHoldsMDurCI (hG := ⟨hG.goose_globalGS, L'⟩) i D' -∗ dbLeftK (hG := ⟨hG.goose_globalGS, L'⟩) i false)

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- (hNS H7, N4 T4 rev. 2, 2026-12-08; etcd-grove-03 #84 7515997593) **The first start's opened `db`, from the
crash-mode open's commit point to the `e` flip** (`dataDbRow`'s second arm): the open's record and its crashed side's
token (`bkRecTok`, the backend's mode hidden), the name `db` pending at the record's inode `i0` against the snapshot
directory's claim history `hs` (no claim on `db`: the name stays under the slot's `.except []` half until the flip),
two later credits for the record's crash law, `γc` pending and the law (O4) `srvOpenLeftLaw`. -/
def dbOpenF (js : Ino) (hs : NamesH) (n : Nat) (γc γo γoq : GName) : IProp GF :=
  iprop(∃ (i0 : Ino) (D : Data) (KB : Data → Data → IProp GF),
    ⌜(∃ c, theFs GF = some c) ∧ ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ hs.ents → y < n → K y) →
      pendNamed i0 (hs.valAfter js K go!"db")⌝ ∗
    bkRecTok i0 D KB γo γoq ∗ £ 1 ∗ £ 1 ∗ dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗ srvOpenLeftLaw KB γc)

variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] in
/-- (B4 S14, 2026-12-04; `notes/etcd-crash-b4.md` S13's wiring) **The `db` row of the data row**: before the backend's
move (`e = false`), once the snapshot directory `js` is made (`ms`'s claim `hs`), the file `db`'s state in the
crash-aware form (`dbKeepF js hs n blank`, `DbKeep.lean`); nothing otherwise (from the move on, the backend's keep
`Kb` holds it), with its durability condition (`dbDurOk`; hNS H7, N3 rev. 5, coordinator-E #84 7505383888: the
`dbKeepF` arm only, h7-n4-specs). (hNS H7, N4 T4 rev. 2, 2026-12-08) Or, at `blank = false`, the first start's opened `db` between the
crash-mode open's commit point and the `e` flip (`dbOpenF`, at the key's `γc`, `γo`). (T4 rev. 3, G-F2, coordinator-E
#84 7547214090) The `dbKeepF` arm holds half of the backend file's one-shot `γk`, pending (code holds the other): the
open's commit joins and shoots it (`dataDbRow_takeK`), and code's copy of the shot refutes the arm at the flip
(`dataDbRow_openArm`). (hNS H7, T4 rev. 4 (G3), coordinator-E #84 7549709927) The `dbKeepF` arm at the file's data
`D`, which the data row's state ghost `γdr` records. -/
def dataDbRow (e : Bool) (ms : DataSub) (n : Nat) (blank : Bool) (D : bbolt.Data) (γc γo γoq γk : GName) : IProp GF :=
  match e, ms with
  | false, some (_, _, some (js, hs)) =>
      iprop((⌜dbDurOk js hs n⌝ ∗ dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank D ∗
          -- (T4 rev. 3, G-F2, coordinator-E #84 7547214090) the backend file's one-shot pending: the open's commit
          -- shoots it, so the arm ends there
          dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Ino)) ∨
        (⌜blank = false⌝ ∗ dbOpenF js hs n γc γo γoq))
  | _, _ => iprop(True)

/-- (B4 S9, §7 option (b)) **The data directory's row of a first start's slot** at the WAL area `h`'s instances and
roots, for the data directory `dd`: `dd` a root `jd` of `h.R` other than the WAL area's, the whole claims on the
names of `dd`, of `member` and of `member/snap` (once made), in a shape every crash keeping the entries below `n`
leaves as a first start's leftovers (`dataLeftH`; `blank`: true once a WAL may be in the WAL directory, so the
slot's `walNoSaveF` is to gain the flag), and `n` committed. The first start's steps that write the data directory
(`bootstrap`) borrow the claims and put them back atomically. (B4 S9: defined, not yet in `srvKeepAt`'s `.first false`
row: `srvKeepFirst_alloc` cannot establish `dataLeftH` from `wal.bootResLeftD`, `notes/etcd-crash-b4.md` §10.)
(B4 S10, 2026-12-04, §10.1's open point) **Half of each claim**: the other half is the callee's, in its
`wal.bootResLeftK` (`dataAreaLeftK`, beside the `.touch` and `db` files it keeps), so the files the callee holds
are tied to the slot's claims by the halves' agreement (`osNames_agree`); a write to the data directory joins the two
halves (opening the slot) and puts them back, the slot's history shape re-established. A crash keeps the slot's
halves (`crashRest_region'` takes a claim at any fraction). In `srvKeepAt`'s `.first false` row (B4 S10).
(B4 S14, 2026-12-04) At the phase's backend flag `e`: while `e = false`, the `db` row (`dataDbRow`, `dbKeepF`), the
file `member/snap/db` in the crash-aware form, moved out of the callee's `wal.bootResLeftK` (`snapLeftK`).
(B4 S24) The sub-claims at `e` (`dataSubRow`): from the move on, the snapshot directory's claim without `db`.
(hNS H7, N2 B2) The data and member directories' claims as `DirCl`s: whole, or split at one name while
`bootstrap` runs (it merges them back before it returns). (hNS H7, N4 T4 rev. 2) At the slot key's one-shot `γc` and open token name `γo`, which the `db` row's `dbOpenF` holds.
(hNS H7, N4 T4 rev. 4 (G-S7b, G-S13; G3), coordinator-E #84 7549400583, 7549709927) And half of the row's state
ghost `γdr` at the row's state but the bound `n`, with the `db` row's data `Dd`: code holds the other half
(`bootstrapContractK`'s pre), the lender state of every lent update on the data directory's claims, so that the row's
claims agree with code's without `osSharedInv`. -/
def dataKeepF (h : WalH GF) (dd : GoString) (blank e : Bool) (γc γo γoq γk γdr : GName) : IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop(∃ (jd : Ino) (cd : DirCl) (ms : DataSub) (n : Nat) (Dd : bbolt.Data),
    ⌜(dd, jd) ∈ h.R ∧ dd ≠ h.r ∧ cleanAbsPath dd ∧ dd.length < 4096 ∧ dataLeftH jd cd ms n blank⌝ ∗
    cd.own jd (1 : Qp).half ∗ dataSubRow e (1 : Qp).half ms ∗ osCommitLb n ∗
    ghostVar γdr (1 : Qp).half (jd, cd, ms, Dd) ∗
    dataDbRow e ms n blank Dd γc γo γoq γk)

end durDefs

/-! ## The run's names -/

section kn
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver in
/-- **The names a member's run keeps for its crash** (the restart case's witnesses). -/
structure SrvKN (GF : BundledGFunctors) where
  γ : SrvRaft
  ρo : ReqNames
  h : WalH GF
  νk : WalNamesK GF
  cid : w64
  γb : backend.VDB
  i0 : Ino
  Dl : backend.Data
  Dn : backend.Data
  J : Ino
  γd : GName
  γm : GName
  /-- the data directory's root inode (the snapshot directory's spine starts there) -/
  jd : Ino
  /-- (hF0e, #84 7467838421 T3; Q3 7469581521) one-shot: `wal.Create` succeeded (`dghostVar γc (own 1) none` while the
  first start's row has `blank = false`, `dghostVar γc DFrac.discard (some (srvOpenKey k))` from the update that flips
  `blank`: it records the witness's open-fixed key) -/
  γc : GName
  /-- (hF0e, T3) one-shot: the first start's backend holds an image in both of its data (shot after
  `restoreAlarms`' commit, before `NewServer` returns); a restart's allocation makes it shot -/
  γi : GName
  /-- (hNS H7, N4 T4 rev. 2, 2026-12-08; etcd-grove-03 #84 7515997593) the first start's crash-mode backend open's
  crashed-side token name (`bootstrapContractK`'s `γt`): allocated by dist with the slot, held by code until the open's
  commit point, by the slot's row (`dbOpenF`) until the `e` flip, then by the backend keep -/
  γo : GName
  /-- (d6 (C), 2026-12-08; coordinator-E #84 7518699000) the stored index's floor: the payload `srvKB` holds its lower
  bounds at both data; its authority is the batch lock's (`metaTMR`'s `Q`, 4a′) -/
  γq : GName
  /-- (d6 (C)) the persisted-index floor `pf` (the lease's `pf_m`, `notes/lease-stage-b.md`): its authority is the
  payload's (`srvKB`, at most both data's index), raised at each sync (`srvOutK`) -/
  γpf : GName
  /-- (hNS H7, (d)+F1 amendment (α), 2026-12-09; coordinator-E #84 7542444690) the first start's WAL row's state ghost
  (`walNoSaveR`'s `γw`, `WalRowSt`): half the row's, half code's (`bootstrapContractK`'s pre); allocated by dist with
  the slot -/
  γw : GName
  /-- (hNS H7, (d)+F1 amendment (u), 2026-12-09; coordinator-E #84 7543997377) one-shot: the first start's opened
  backend file (`dghostVar γk (own 1) none` from the slot's allocation; T4 rev. 3 (G-F2, #84 7547214090): half code's,
  half in the row's `dbKeepF` arm, joined and shot at the open's inode `i0` by the open's commit, a copy in the slot's
  `e` arm), so that the flip refutes the `dbKeepF` arm and `Create`'s end finds the witness's `i0` code's -/
  γk : GName
  /-- (hNS H7, T4 rev. 4 (G-S7b, G-S13; G3), coordinator-E #84 7549400583, 7549709927) the first start's data row's
  state ghost: half in `dataKeepF` at the row's `(jd, cd, ms, Dd)`, half code's (`bootstrapContractK`'s pre,
  `srvMemberDir`'s fresh arm); code's half is the lender state of every lent update on the data directory's claims
  (`osNamesLend`'s `Ld`, N3's `osAUnc`), so the row's claims agree with code's without `osSharedInv` -/
  γdr : GName
  /-- (#92 landing 2b-2 stage 1) the first start's crash-mode backend open's exchange token name (the mode's `gq`,
  `inoPark`): allocated and held with `γo` (code until the open's commit point, the slot's row `dbOpenF` until the `e`
  flip, then the backend keep, as the opener's share `inoHold`) -/
  γoq : GName

end kn

section openKey
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] {GF : BundledGFunctors}
/-- (hF0e Q3, #84 7469581521) **What the backend's open and `wal.Create` fix of the witness `k`**: the WAL handle's key
(`walHKey`, as `srvHdlShot`'s), the cluster id, the backend file, the snapshot directory and the data directory's root
inode. `γc`'s shot records it, so that the arm ties the slot's witness to its post's. -/
def srvOpenKey (k : SrvKN GF) : SrvOpenKeyT := (walHKey k.h, k.cid, k.i0, k.J, k.jd)

end openKey

section keepCtx
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **The file system extension's instances** a run over the keep slot needs (M0 decision 2): `srvKeepInv`'s and the
keep rows' context (`SrvKeep.lean`'s section `keepDefs`), carried by `SrvCustody.gen` so that a solo user's context
has none (as `WalA` packs its own). (hNS H3, 2026-12-07: moved down here from `MemberDir.lean`, for
`bootstrapContractK`.) -/
structure SrvKeepCtx where
  ext : ExtSemantics Fs.fsExt
  semOk : Fs.FsSemOk (S := ext)
  has : HasExt Fs.fsExt

end keepCtx

section keepDefs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- (hNS H4, 2026-12-07, F3) **Two witnesses with one open key over one WAL area have the same WAL, cluster id,
backend file, snapshot and data directories** (`walH_eq_of_key`: the area is what no ghost variable can record, the
key `srvKeyF` pins it). -/
theorem srvKN_eq_of_openKey {k k' : SrvKN GF} (hk : srvOpenKey k = srvOpenKey k')
    (ha : k.h.toWalA = k'.h.toWalA) :
    k.h = k'.h ∧ k.cid = k'.cid ∧ k.i0 = k'.i0 ∧ k.J = k'.J ∧ k.jd = k'.jd := by
  simp only [srvOpenKey, Prod.mk.injEq] at hk
  obtain ⟨hh, hc, hi, hJ, hjd⟩ := hk
  exact ⟨walH_eq_of_key ha hh, hc, hi, hJ, hjd⟩

/-- (hNS H4) `γc`'s shots agree. -/
theorem srvOpenShot_agree (γc : GName) (x y : SrvOpenKeyT) :
    dghostVar (GF := GF) γc DFrac.discard (some x) ∗ dghostVar γc DFrac.discard (some y) ⊢ ⌜x = y⌝ := by
  iintro ⟨H1, H2⟩
  ihave %Hv := dghostVar_agree γc (some x) DFrac.discard (some y) DFrac.discard $$ H1 H2
  ipureintro; exact Option.some.inj Hv

/-- (hNS H4) `γc` pending is not shot. -/
theorem srvOpenPending_shot (γc : GName) (y : SrvOpenKeyT) :
    dghostVar (GF := GF) γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗ dghostVar γc DFrac.discard (some y) ⊢
      False := by
  iintro ⟨H1, H2⟩
  ihave %Hv := dghostVar_valid_2 γc (none : Option SrvOpenKeyT) (DFrac.own 1) (some y) DFrac.discard $$ H1 H2
  exfalso; exact absurd Hv.2 (by simp)
/-- The snapshot directory's invariant's parameters in the member's image (`srvCrashImageAt`'s row). -/
abbrev srvSnapKeepK (k : SrvKN GF) (dd : GoString) : IProp GF :=
  snapDirKeepR (config.snapDirOf dd) k.γd (srvImageM k.γ)
    (fun j => monoNatLbOwn k.γm (uint.nat j + 1))

/-- (hF0e S3b, etcd-grove-03's ruling #84 7471648132 and (i) 7471796484) **A first start's slot after `newRaftNode`,
before the first image is committed** (`srvKeepAt`'s `.first true true true` with `γi` pending): `γi` pending (its
half, `false`), the loop's half of the WAL view at `rnViewK0` with the fresh flag `true` (no `Save` yet: the body's
history is empty, `rnDurBodyK`), the empty snapshot map at `γd` (`snapDirKeep` is allocated at `γi`'s shot, not at
`newRaftNode`), the data directory's row at `blank = e = true` (`dataKeepF`, as `.first false _ true`'s), and the WAL
area's persistent pieces carried from `.first false`'s row at the flip (the root's durability, the incarnation
recorded clean, the area facts): what a crash here needs to leave a first start's leftovers (`memberFirstL`). -/
def srvFirstPend (k : SrvKN GF) (γd : GName) (dd : GoString) : IProp GF :=
  letI := k.h.ext; letI := k.h.semOk; letI := k.h.has
  iprop(dghostVar k.γi (DFrac.own (1 : Qp).half) false ∗ rnWalViewKF k.νk rnViewK0 true ∗
    ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∗ dataKeepF k.h dd true true k.γc k.γo k.γoq k.γk k.γdr ∗
    WalFs.dirDurable (W := k.h.W) k.h.r ∗ WalFs.walCleanI (W := k.h.W) k.h.dir k.h.γ.inc ∗
    ⌜WalFs.InArea k.h.r k.h.dir go!"wal" ∧ cleanAbsPath k.h.r ∧ k.h.Sio.path k.h.dir ∧ (k.h.r, k.h.jr) ∈ k.h.R⌝)

/-- **The run's names' pure facts** for member `id` of raft names `γ` (up to the request registry) with
data directory `dd`: the WAL directory and metadata, the snapshot directory's names, the program's
file-system context (B7), and the geometry (T8's, from the boot's roots): the data directory `dd` is a root
at `jd`, the WAL area `h.r` a root at `h.jr`, other than `dd`, the WAL directory below it, `snapDirOf dd`
the path `dd/member/snap`, and its index files' paths fit (`snapDir_split`'s premise). -/
def srvKNOk (γ : SrvRaft) (id : w64) (dd : GoString) (k : SrvKN GF) : Prop :=
  (∃ r : GName, k.γ = { γ with reg := r }) ∧ k.h.dir = srvWalDirOf dd ∧
    k.h.md = walMetaEnc id k.cid ∧ k.γ.snapLoc id = some k.γd ∧ (∃ c, theFs GF = some c) ∧
    (dd, k.jd) ∈ k.h.R ∧ (k.h.r, k.h.jr) ∈ k.h.R ∧ k.h.r ≠ dd ∧
    IsUnder k.h.r k.h.dir ∧
    config.snapDirOf dd = joinPath dd [go!"member", go!"snap"] ∧
    ∀ i, PathFits (snap.snapDBPath (config.snapDirOf dd) i)

/-! ## The keep slot (§9, as revised by Revision 1, §R1.3) -/

/-- The keep slot's phase: a first generation's (`node`: raft's state moved into `rnDurInvK`; `snap`: the
snapshot map moved into `snapDirKeep`; `be`: the backend's crash invariant added), a restart's (`node`: raft's
state moved into `rnDurInvK`, P4-5: as the first start's, after `newRaftNode`, since the open WAL `rnDurInvK` is over
exists only then; `open`: the backend open, its crash invariant in place of the closed durable file), or a stopped
run's. -/
inductive SrvKeepPh | first (node snap be : Bool) | restart (node «open» : Bool) | stopped

instance SrvKeepPh.countable : Pos.Countable SrvKeepPh :=
  .ofInjective (fun
      | .first n s e => Pos.Countable.encode ((0 : Nat), n, s, e)
      | .restart n o => Pos.Countable.encode ((1 : Nat), n, o, false)
      | .stopped => Pos.Countable.encode ((2 : Nat), false, false, false))
    (by rintro (⟨a, b, c⟩ | ⟨a, b⟩ | _) (⟨d, e, f⟩ | ⟨d, e⟩ | _) h <;> have h := Pos.encode_inj h <;> simp_all)

/-- (P4-5) **The phases before raft's state moved into `rnDurInvK`**: a first start's (all of them: the first
generation's keep `KeepF`) and a restart's before `newRaftNode`. -/
def SrvKeepPh.preRaft : SrvKeepPh → Prop
  | .first _ _ _ => True
  | .restart n _ => n = false
  | .stopped => False

/-- The phase variable (half in the slot, half with the code that moves it). -/
def srvKeepPh (γph : GName) (q : Qp) (ph : SrvKeepPh) : IProp GF := ghostVar γph q ph


/-- **The slot's key** (Revision 1, review D5 F-B3): which witnesses `k` a phase may hold. It is pure and fixed for
the generation, so the specs tie the slot's pieces to their binders without a ghost variable over `SrvKN`. -/
abbrev SrvKeepKey (GF : BundledGFunctors) := SrvKeepPh → SrvKN GF → Prop

/-- **A first start's key**: the pieces are this run's (`k.ρo = ρ`), (hNS H3, 2026-12-07; etcd-grove-03 #84 7469658628)
with T3's one-shots the names `γc`, `γi` allocated with the slot (pending; `srvMemberDir (gen, fresh)` carries them),
so that the arm's and the slot's one-shots are the same. (hNS H4, 2026-12-07; Q-D, etcd-grove-03 #84 7471796484) And
raft's names `γ` (the registry included: `srvDurKeep k.γ` reads it, `srvKNOk` leaves it free), the WAL area `a` (what
no ghost variable can record: `srvKN_eq_of_openKey` needs it beside `γc`'s shot) and raft's snapshot hook `sd` (the
one `newRaftNode` allocates the durability at): dist fixes all three at the slot's allocation, so that the gen arm
names the slot's witness after `bootstrap` (F3). (hNS H7, N4 T4 rev. 2, 2026-12-08) And the open's crashed-side token
name `γo`, allocated with the slot. (hNS H7, (α), 2026-12-09) And the WAL row's state ghost `γw`. (hNS H7, (d)+F1
amendments (u), (v″), 2026-12-09; coordinator-E #84 7543997377) And the backend file's one-shot `γk`, and the snapshot
directory's map `γd` (the slot's: `srvKPayEq`'s caller's witness then has it). (hNS H7, T4 rev. 4) And the data row's
state ghost `γdr`. -/
def srvKeyF (ρ : ReqNames) (γ : SrvRaft) (γc γi γo γoq : GName) (a : WalA GF) (sd : w64 → IProp GF) (x : CrashNames)
    (γw γk γd γdr : GName) :
    SrvKeepKey GF := fun _ k => k.ρo = ρ ∧ k.γ = γ ∧ k.γc = γc ∧ k.γi = γi ∧ k.γo = γo ∧ k.h.toWalA = a ∧
      k.νk.sd = sd ∧ k.νk.x = x ∧ k.γw = γw ∧ k.γk = γk ∧ k.γd = γd ∧ k.γdr = γdr ∧ k.γoq = γoq

/-- **A restart's key**: the names the boot allocated from the image: the removal counter `γm` and the image's
writer `ρo`. While the backend is closed and not yet opened (`.restart _ false`), its file is at the image's data
`D`. That constraint is phase-indexed: `.stopped` holds the data the stop closed. (P4-5: raft's crash-aware
durability `νk` and the WAL `h` are no longer the key's: `rnDurInvK` is over the open WAL, which `NewServer` opens,
so the boot cannot fix them; the callee picks them when it moves `node`.) -/
def srvKeyR (ρo : ReqNames) (γm : GName) (D : backend.Data) : SrvKeepKey GF :=
  fun ph k => k.ρo = ρo ∧ k.γm = γm ∧ (∀ n, ph = .restart n false → k.Dn = D)

/-- **The key at a phase, by the names a restart's image gives** (P4-6): the key holds of every witness whose
writer is `ρo`, removal counter `γm` and backend data `Dn` (`srvKeepAt`'s `.restart false _`, which has no witness). -/
def srvKeyAt (kr : SrvKeepKey GF) (ph : SrvKeepPh) (ρo : ReqNames) (γm : GName) (Dn : backend.Data) : Prop :=
  ∀ k : SrvKN GF, k.ρo = ρo → k.γm = γm → k.Dn = Dn → kr ph k

theorem srvKeyR_at (ρo : ReqNames) (γm : GName) (D : backend.Data) (ph : SrvKeepPh) :
    srvKeyAt (GF := GF) (srvKeyR ρo γm D) ph ρo γm D :=
  fun _ h1 h2 h3 => ⟨h1, h2, fun _ _ => h3⟩

/-- What the slot holds at phase `ph`, for member `id` of raft names `γ` with data directory `dd`, over the backend's
open and closed keeps `Kb`/`Kbc` (T10's: fixed definitions in the specs, never binders) and the key `kr`; `Sr` is
a restart's raft state (the image's), which a restart's slot holds until `newRaftNode` moves it (P4-5). -/
def srvKeepAt (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Sr : RaftState)
    (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) : SrvKeepPh → IProp GF
  -- (B4 S4, 2026-12-04, route 1) the phase rule: the snapshot map moves into `snapDirKeep` in the same update as
  -- raft's durability (`s = n`), and the backend's keep is in place by then (`n = true → e = true`). (hF0e S3b,
  -- #84 7471648132) Within `.first true true true`, `snapDirKeep` itself is allocated at `γi`'s shot: before it the
  -- row holds the empty map (`srvFirstPend`). After the move
  -- (`.first true true true`) the content is a restart's (`.restart true true`'s, at a witness `k`: B4-F's `n = true`
  -- case is the restart crash law, route 2); before it, the WAL area's keep with no save yet (`walNoSaveF`, route
  -- 3; B4 S10: with the data directory's claims, `dataKeepF`, at the WAL row's flag `blank`), raft's initial state
  -- with the vacancy's crash token, the empty snapshot map, and (G3) from the backend's
  -- move on the backend's crash keep and the durable spine, at a witness agreeing with the WAL arm. (B4 S24) The WAL
  -- area's pure facts at allocation (`walAreaFreshA`'s, and its root a root of the area's roots), which a crash
  -- before raft's durability needs to give the leftovers back (`memberAreas_crashLeft`'s `hp`, `hr`).
  | .first n s e => iprop(⌜s = n ∧ (n = true → e = true)⌝ ∗
      if n then iprop(∃ k : SrvKN GF, ⌜srvKNOk γ id dd k ∧ kr (.first n s e) k⌝ ∗
        (srvDurKeep k.γ id k.νk k.h ∗ srvWalKeep k.h) ∗
        osSpineDur k.jd [go!"member", go!"snap"] k.J ∗ Kb k ∗
        -- (hF0e, #84 7468444054, etcd-grove-03's fragment) the first image committed (and the snapshot directory's
        -- keep, allocated at `γi`'s shot), or not yet and no `Save` yet (`srvFirstPend`; S3b, #84 7471648132)
        ((dghostVar k.γi DFrac.discard true ∗ srvSnapKeepK k dd) ∨ srvFirstPend k γd dd))
      else iprop(∃ (h : WalH GF) (blank : Bool), ⌜h.dir = srvWalDirOf dd ∧ WalFs.InArea h.r h.dir go!"wal" ∧
          cleanAbsPath h.r ∧ h.Sio.path h.dir ∧ (h.r, h.jr) ∈ h.R ∧
          -- (hNS H4, 2026-12-07; Q-D) the key's witnesses are over this row's WAL area (`srvKeyF`'s `a`)
          ∀ (k : SrvKN GF) (ph : SrvKeepPh), kr ph k → k.h.toWalA = h.toWalA⌝ ∗ srvWalKeep h ∗
        -- (hNS H7, (d)+F1 (α)) the WAL row at the key's state ghost `γw`
        (∃ γw : GName, ⌜∀ (k : SrvKN GF) (ph : SrvKeepPh), kr ph k → k.γw = γw⌝ ∗ walNoSaveR h blank e γw) ∗
        -- (hNS H7, (d)+F1 amendments (x1), (x3r), coordinator-E #84 7544528693) the key's witnesses at one backend
        -- file one-shot `γk`, at raft's names `γ` up to the registry, and at a snapshot map the cluster names
        ⌜(∃ γk : GName, ∀ (k : SrvKN GF) (ph : SrvKeepPh), kr ph k → k.γk = γk) ∧
          ∀ (k : SrvKN GF) (ph : SrvKeepPh), kr ph k →
            (∃ r : GName, k.γ = { γ with reg := r }) ∧ γ.snapLoc id = some k.γd⌝ ∗
        -- (hNS H7, N4 T4 rev. 2) the data row at the key's `γc`, `γo`
        -- (T4 rev. 3, G-F2) and at the key's `γk`
        -- (hNS H7, T4 rev. 4) and at the key's `γdr`
        (∃ γc γo γoq γk γdr : GName, ⌜∀ (k : SrvKN GF) (ph : SrvKeepPh), kr ph k →
            k.γc = γc ∧ k.γo = γo ∧ k.γoq = γoq ∧ k.γk = γk ∧ k.γdr = γdr⌝ ∗
          -- (hNS H7, (d)+F1 amendment (t), coordinator-E #84 7543997377) from the backend's move on, at `blank = true`
          dataKeepF h dd (blank || e) e γc γo γoq γk γdr) ∗
        -- (hNS H4 (4b), 2026-12-08; G7 (A)) the key's witnesses are at this row's arm `x`
        raftState γ.cl id RaftState.init ∗
        (∃ x, nodeCrashTok γ.cl id x ∗ ⌜∀ (k : SrvKN GF) (ph : SrvKeepPh), kr ph k → k.νk.x = x⌝) ∗
        ghostMapAuth γd 1 (∅ : GMap w64 Unit) ∗
        (if e then ∃ k : SrvKN GF, ⌜srvKNOk γ id dd k ∧ kr (.first n s e) k ∧ k.h = h ∧
            -- (hNS H7, (d)+F1 amendment (x4), coordinator-E #84 7544528693) the key holds of the witness rehandled
            ∀ (h' : WalH GF) (c : w64) (ph : SrvKeepPh), h'.toWalA = k.h.toWalA → kr ph { k with h := h', cid := c }⌝ ∗
            osSpineDur k.jd [go!"member", go!"snap"] k.J ∗ Kb k ∗
            -- (hNS H7, (d)+F1 amendment (u)) the backend file's one-shot, shot at the witness's `i0`
            dghostVar k.γk DFrac.discard (some k.i0) ∗
            -- (hF0e, #84 7467838421 T2) the tie of the WAL row's `blank` to `wal.Create`'s one-shot
            ((⌜blank = false⌝ ∗ dghostVar k.γc (DFrac.own 1) (none : Option SrvOpenKeyT)) ∨
             (⌜blank = true⌝ ∗ dghostVar k.γc DFrac.discard (some (srvOpenKey k))))
         else True)))
  | .restart true o => iprop(∃ k : SrvKN GF, ⌜srvKNOk γ id dd k ∧ kr (.restart true o) k⌝ ∗
      (srvDurKeep k.γ id k.νk k.h ∗ srvWalKeep k.h) ∗
      srvSnapKeepK k dd ∗
      osSpineDur k.jd [go!"member", go!"snap"] k.J ∗ (if o then Kb k else Kbc k) ∗
      -- (hF0e, #84 7467838421 T2) a restart's witness: both one-shots shot
      dghostVar k.γi DFrac.discard true ∗ dghostVar k.γc DFrac.discard (some (srvOpenKey k)))
  -- (P4-5, P4-6: decided by etcd-grove-03) before `newRaftNode`, only what the image gives directly: raft's state
  -- `Sr` with the vacancy's crash token and the snapshot directory's keep, at the member's snapshot names `γd'` and
  -- a removal counter `γm` that the key holds of (`srvKeyAt`: every witness with the writer `ρo`, the counter `γm`
  -- and the backend data `Dn`; no witness `SrvKN` here, which would name a WAL handle the image does not have).
  -- No WAL area keep (the image's WAL files are `NewServer`'s: `walFilesC` holds no `walInv`), no backend keep or
  -- spine (the image has neither `Kbc k` nor the geometry `srvKNOk` names): those come in with raft's, at
  -- `.restart true _`; a crash before then restarts from the image (B4). (B4R-10) While the backend is closed
  -- (`o = false`), two later credits, which the backend's open hands to its open row (`bkRecAt_crash`'s, which the
  -- open's atomic commit cannot make: the allocation supplies them; `crashK.srvKeepRF`'s closed arm).
  | .restart false o => iprop(∃ (ρo : ReqNames) (γm γd' : GName) (Dn : backend.Data),
      ⌜γ.snapLoc id = some γd' ∧ srvKeyAt kr (.restart false o) ρo γm Dn⌝ ∗
      raftState γ.cl id Sr ∗ (∃ x, nodeCrashTok γ.cl id x) ∗
      snapDirKeepR (config.snapDirOf dd) γd' (srvImageM γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) ∗
      (if o then True else £ 1 ∗ £ 1))
  | .stopped => iprop(∃ k : SrvKN GF, ⌜srvKNOk γ id dd k ∧ kr .stopped k⌝ ∗
      srvDurKeep k.γ id k.νk k.h ∗ srvWalKeep k.h ∗ srvSnapKeepK k dd ∗
      osSpineDur k.jd [go!"member", go!"snap"] k.J ∗ Kbc k ∗
      -- (hF0e, #84 7467838421 T2) both one-shots shot
      dghostVar k.γi DFrac.discard true ∗ dghostVar k.γc DFrac.discard (some (srvOpenKey k)))


def srvKeepN : Namespace := nroot.@"srvKeep"

namespace bkImage

/-- **The name `db` of the snapshot directory `k.J` names the backend file `k.i0`, across a crash** (hNS H3, 2026-12-07: moved down here from dist/crash's `BackendKeep.lean`, for the first-start contract's law (O1); name and body unchanged): the name's
claim and its crash promise at the claim's history (`fileAtCrashF`'s rows at `durNamed`), with the shared mode's
invariant on the run's roots (`nameCrash_crash` opens it; K-5) and the program's file-system instances (`srvKNOk`'s
`theFs` fact: the new generation's `fileHolds` is at them; K-5). (hNS H7, T2, 2026-12-08, coordinator-E #84 7503227451
after etcd-grove-03's 7503184417; ledger "hNS H7 T2") **Half of the claim** (`srvRowShare`'s value, `InvBoot.lean`,
which this module does not import): code holds the other half (`bootOkK`'s crash `Hpath`, `bPathQ … srvRowShare`), as
B4-R's `bkNameFQ` splits the restart's; both backend keeps (`KeepB`, `KeepBc`) name the claim only through this. -/
def srvDbName (k : SrvKN GF) : IProp GF :=
  iprop(⌜∃ c, theFs GF = some c⌝ ∗ osSharedInv k.h.R ∗
    ∃ h : NamesH, osNames k.J (.only [go!"db"]) (DFrac.own (1 : Qp).half) h ∗
      nameCrash h k.J go!"db" (durNamed k.i0))

end bkImage

end keepDefs

section slot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The slot (persistent), at the generation `L`. The specs pass the generation they run in (`hG.goose_localGS`,
review D5 F-A1), read at the Go context `lctx` of the section's `go.Semantics`/`Assumptions` (as `MemberGen`'s `atCtx`:
`L` itself when its context is `lctx`). (CS-8, 2026-12-02, etcd-grove-03's decision (2)) The body also holds two
later credits `£ 2`, which the generation's crash handler takes with the content (P4-2's "two credits short":
`memberGen_crash.law`'s `£ 1` and `memberKeepS`'s); a code step that opens the slot to move the phase puts them back.
(P4-4, 2026-12-02, etcd-grove-03's option 1) The body is the content or the crashed side `crashed ∗ token γt` (kvraft's
`udpBootBody` pattern): the generation's crash handler, which owns `token γt` (the boot gives it beside the run), takes
the content and closes the slot on the crashed side; a code step refutes that side with `notCrashed` of `L`. -/
def srvKeepInv (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Sr : RaftState) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
  inv srvKeepN iprop((£ 2 ∗ ∃ ph, srvKeepPh γph (1 : Qp).half ph ∗ srvKeepAt γ id dd γd Sr Kb Kbc kr ph) ∨
    (crashed (hC := L.goose_crashGS) ∗ token γt))

/-- The slot's content side (`srvKeepInv`'s left disjunct), at the generation `L`. -/
def srvKeepBody (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Sr : RaftState) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph : GName) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
  iprop(£ 2 ∗ ∃ ph, srvKeepPh γph (1 : Qp).half ph ∗ srvKeepAt γ id dd γd Sr Kb Kbc kr ph)

theorem srvKeepInv_eq (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Sr : RaftState) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (L : GooseLocalGS GF) :
    srvKeepInv (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph γt L =
      inv srvKeepN iprop(srvKeepBody (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph L ∨
        (crashed (hC := L.goose_crashGS) ∗ token γt)) := rfl

instance srvKeepInv_persistent (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Sr : RaftState)
    (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (γph γt : GName) (L : GooseLocalGS GF) :
    Persistent (srvKeepInv (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph γt L) := by
  rw [srvKeepInv_eq]; infer_instance

/-- **The slot allocated at a generation's boot** (P4-4): from its content, the slot, its crash token (for the
generation's crash handler) and the other half of the phase. -/
theorem srvKeepInv_alloc (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Sr : RaftState) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (L : GooseLocalGS GF) (ph : SrvKeepPh) (E : CoPset) :
    ⊢ £ 2 -∗ (letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
        srvKeepAt γ id dd γd Sr Kb Kbc kr ph) ={E}=∗
      ∃ γph γt, srvKeepInv (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph γt L ∗
        srvKeepPh (hG := ⟨G, L⟩) γph (1 : Qp).half ph ∗ token (GF := GF) γt := by
  iintro Hlc Hat
  imod ghostVar_alloc (GF := GF) ph with ⟨%γph, Hw⟩
  icases (ghostVar_split_half (GF := GF) γph 1 ph).1 $$ Hw with ⟨Hw1, Hw2⟩
  imod token_alloc (GF := GF) with ⟨%γt, Htk⟩
  imod inv_alloc srvKeepN E iprop(srvKeepBody (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph L ∨
      (crashed (hC := L.goose_crashGS) ∗ token γt)) $$ [Hlc Hat Hw1] with #Hinv
  · inext
    ileft
    unfold srvKeepBody srvKeepPh
    iframe Hlc
    iexists ph
    iframe Hw1 Hat
  imodintro
  iexists γph, γt
  rw [srvKeepInv_eq]
  unfold srvKeepPh
  iframe Hinv Hw2 Htk

/-- **The slot at the generation's crash** (P4-4): with the slot's crash token and `crashed` of `L`, the content
(its two credits out from under the later), the slot closed on its crashed side. -/
theorem srvKeepInv_crash (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Sr : RaftState) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (L : GooseLocalGS GF) (E : CoPset) (hE : ↑srvKeepN ⊆ E) :
    ⊢ srvKeepInv (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph γt L -∗ crashed (hC := L.goose_crashGS) -∗
      token (GF := GF) γt ={E}=∗
      £ 2 ∗ ▷ (letI : HeapGS HasLC.hasLC GF := ⟨G, { L with goose_go_local_context := lctx }⟩
        iprop(∃ ph, srvKeepPh γph (1 : Qp).half ph ∗ srvKeepAt γ id dd γd Sr Kb Kbc kr ph)) := by
  iintro #Hinv #Hcr Htk
  rw [srvKeepInv_eq]
  imod inv_acc hE $$ Hinv with ⟨Hb, Hclose⟩
  icases later_or.1 $$ Hb with (Hb | ⟨-, >Htk'⟩)
  rotate_left
  · iexfalso; iapply token_exclusive $$ Htk Htk'
  unfold srvKeepBody
  icases Hb with ⟨>Hlc, Hb⟩
  imod Hclose $$ [Htk] with -
  · inext
    iright
    iframe Hcr Htk
  imodintro
  iframe Hlc Hb

/-- **The slot opened by a code step of the generation `L`** (P4-4): `notCrashed` of `L` refutes the crashed side;
the step closes it with the content. -/
theorem srvKeepInv_acc (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Sr : RaftState) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt : GName) (L : GooseLocalGS GF) (E : CoPset) (hE : ↑srvKeepN ⊆ E) :
    ⊢ srvKeepInv (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph γt L -∗ notCrashed (hC := L.goose_crashGS) ={E, E \ ↑srvKeepN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ ▷ srvKeepBody (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph L ∗
      (▷ srvKeepBody (lctx := lctx) γ id dd γd Sr Kb Kbc kr γph L ={E \ ↑srvKeepN, E}=∗ True) := by
  iintro #Hinv Hnc
  rw [srvKeepInv_eq]
  imod inv_acc hE $$ Hinv with ⟨Hb, Hclose⟩
  icases later_or.1 $$ Hb with (Hb | ⟨>Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imodintro
  iframe Hnc Hb
  iintro Hb
  iapply Hclose
  inext
  ileft
  iexact Hb

end slot

end EtcdGrove
end Perennial
