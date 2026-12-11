/- Lean-first (no Rocq counterpart).

# The backend's image across a crash (etcd-dist D6, task T10)

`notes/etcd-dist-d6.md`, "T10 design". Definitions and law statements (no axiom, no `sorry`), and the crash
image from T10's rows (`crashImage_ofR`, 2026-12-01).

* `bkImg`: the image facts of one backend data `D` at the run's names (the backend rows of
  `srvCrashImageAt`, with the membership row **weakened** to "the configuration at `i` or at `i + 1`":
  the server's hooks write a conf change's `confState` before the change's own batch-lock cycle moves the
  consistent index, so a commit in between stores the next configuration beside the old index).
* `bkPayload`: what the backend's crash record carries beside `dbCrashKeep` (C-I1): the image of each
  data a crash can leave (`Dl`, `Dn`).
* `kbStep.law`, `kbSync.law`: the two client laws the backend's commit invariant applies to a client
  payload `KB Dl Dn` (the commit point, inside `Tx.Commit`'s update with C-I1's `_take`/`_putStep`; the
  resync after a returned commit). C-I1's announcement and its law `kbAnnounce.law` went with the record
  laws' restatement (2026-11-25, bbolt-crash).
* (Applied 2026-11-25, approved by coordinator-E, #50 item 2: `wal.crashImageR`, `confRowW`, `snapRowB2`
  and the restated `srvCrashImageAt` are in `etcdserver/InvCrashImage.lean`.)
* (Ported to `lean` 2026-12-01, `notes/etcd-crash-t7.md`: C-I1's record is `backend/CrashLaws.lean`'s
  `dbCrashKeep`, whose laws bbolt's crash proof proves; the crash premise is `bbolt.BoltCrashDb`.)
* `memberImageRowsR`, `memberBackend.law`: T10's law for T7, in place of `memberImage.law`,
  `memberDbNamed.law` and T7's own `dbCrash` step (the record cannot sit in `memberKeepR`: the running
  backend needs it at every commit, so it lives in a crash-aware invariant, `KeepB`). In two phases since
  2026-12-01 (take the file, then the image: `notes/etcd-crash-t7.md` § "MG-4"). Since K-2 (2026-12-03) the
  only backend law of the member's crash law (P6), at the open keep and the closed one; the laws it replaced
  are gone.
* `crashImage_ofR`: `srvCrashImageAt` from `memberImageRowsR` (the raft-term key's row from `bkImg`'s `rkCert`, the committed-pair row from `bkTermRow`,
  `bkTermRow_pair`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrash

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bkImage

open Iris Iris.BI Fs backend

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

-- `bkTermRow`: moved to etcdserver's `InvCrashImage.lean` (same name; `srvCrashImageAtK` carries it, B4R-W8, 2026-12-06)

/-- **The image facts of the backend data `D` at index `i`** (T10): a committed prefix `A` of the
server's log reaching `i`, `D`'s rest buckets and stored index (`imageRestAt`), its `Key` bucket mvcc's
image of the KV model of `A` (`mvccImage`), the image's state reachable (`imageStOk`), the membership at
`i` (`confAt`) and the stored `confState` (`confRowW`). `srvCrashImageAt`'s backend rows, without the
file and the snapshot counter. (T10s3b-12, the boot fix (D), `notes/keepguard-optD/t10-t4-impact.md` §3 item 6:
and the stored term is the term of `A`'s last entry, the committed entry at `i`, `bkTermRow`: the supply of the
crash image's guarded term row, which the boot step's term check reads.) (cindex step 2, T6, (b2), 2026-12-10)
And the stored raft-term key certified (`rkCert`): the crash image's T6 row, which the term row does not give. -/
def bkImg (γ : SrvRaft) (ρ : ReqNames) (i : w64) (A : List EntryModel) (D : Data) (m : Membership) :
    IProp GF :=
  iprop(srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧
      -- (A)/(D3), 2026-12-07, #84 7468034386, 7470550615: at index 0 the db may lack the alarm bucket
      (imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D ∨
        (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
          imageRestAt ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) (D.insert go!"alarm" ∅))) ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧ bkTermRow A D⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    -- (cindex step 2, T6, (b2), 2026-12-10) the stored raft-term key certified (`srvCrashImageAt`'s row)
    rkCert γ.cl (metaRaftTermOf D) ∗
    confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m)

/-- (A)/(D3), 2026-12-07: the stored index of `bkImg`'s data is `i` in both cases of its rest row (the alarm bucket
is not the meta one). -/
theorem bkImgRest_ci {γk bl L} {i : w64} {D : Data}
    (h : imageRestAt γk bl i L D ∨
      (i = W64 0 ∧ D.lookup go!"alarm" = none ∧ imageRestAt γk bl i L (D.insert go!"alarm" ∅))) :
    dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i := by
  rcases h with h | ⟨-, -, h⟩
  · exact h.1
  · have h1 := h.1
    rw [dget_insert] at h1
    have hne : go!"alarm" ≠ go_etcd_io.etcd.server.v3.storage.schema.metaName := by decide
    simpa [hne] using h1

/-- `D` is an image at some index. -/
def bkImgAny (γ : SrvRaft) (ρ : ReqNames) (D : Data) : IProp GF :=
  iprop(∃ (i : w64) (A : List EntryModel) (m : Membership), bkImg γ ρ i A D m)

/-- **The crash payload beside the record `dbCrashKeep γb i0 Dl Dn`** (T10): every data a crash
can leave (`dbCrash`'s `Dl`, `Dn`) is an image. -/
def bkPayload (γ : SrvRaft) (ρ : ReqNames) (Dl Dn : Data) : IProp GF :=
  iprop(□ bkImgAny γ ρ Dl ∗ □ bkImgAny γ ρ Dn)

/-- (B4 S25) **No image is the data of a first start before `wal.Create`**: every image has the `members`
bucket (`bkRestAtL`: the rest buckets are the model's, which keeps `restBootBk`'s), and neither the empty
database nor the meta bucket alone has it. So a payload `bkPayload` (hence `srvKB`) holds of no data that
`dbLeft`'s `blank = false` arm admits: a backend whose crash payload is `srvKB` from its open (`KeepB`) cannot
carry "the data is empty or meta-only" (GQ-1) beside it. -/
theorem bkImgAny_not_fresh (γ : SrvRaft) (ρ : ReqNames) (D : Data)
    (hD : D = ∅ ∨ D = (∅ : Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅) :
    bkImgAny (GF := GF) γ ρ D ⊢ False := by
  unfold bkImgAny bkImg
  iintro ⟨%i, %A, %m, _Hl, %h, _Hk, _Hr, _Hc, _Hw⟩
  obtain ⟨-, hr, -, -⟩ := h
  have hs := restModel_isSome ρ.rd.kv.c0 γ.boot (ρ.rd.raft.pre ++ A) go!"members"
    (by simp [restBoot, restBootBk, (by decide : go!"members_removed" ≠ go!"members"),
      (by decide : go!"cluster" ≠ go!"members")])
  have hne : go_etcd_io.etcd.server.v3.storage.schema.metaName ≠ go!"members" := by
    decide
  have hna : go!"alarm" ≠ go!"members" := by decide
  -- (A)/(D3) in both cases the rest buckets' data lacks `members`
  rcases hr with ⟨-, -, hL, -⟩ | ⟨-, -, ⟨-, -, hL, -⟩⟩
  · have hm := bkRestAtNAL_other hL go!"members" (by decide) (by simp [auth.authBkts]) (by decide)
    unfold bkRestOf at hm
    rw [← hm] at hs
    rcases hD with rfl | rfl
    · simp at hs
    · simp [hne] at hs
  · have hm := bkRestAtNAL_other hL go!"members" (by decide) (by simp [auth.authBkts]) (by decide)
    unfold bkRestOf at hm
    rw [← hm] at hs
    rcases hD with rfl | rfl
    · simp [hna] at hs
    · simp [hne, hna] at hs

/-! ### The backend's client laws on a crash payload `KB` (generic; the backend applies them) -/

open Classical in
/-- **At the commit point** (inside `Tx.Commit`'s update, built by the backend from C-I1's
`dbCrashKeep_take`/`_putStep`: the data changes from `Dn` to `S`, the version by one): the batch lock's
view of the session's data `S` (`CV S`: the lock's client resource `W` and hooks' resource `Pk` with the
readers' quarter, the hook's keys and the tracked buckets at `S`, backend-supplied; the committing thread
holds the lock, so it frames `CV S` into the update) moves the payload as `_putStep` moves the record: the
fallback to `Dn` (or kept, when the commit kept the data), the committed data to `S`. The server's proof is
mvcc's `mvccImage_commit.law` (proposed) plus the batch lock's image row (T10's row of `consInv`).
(Restated 2026-11-25 with C-I1's record laws, bbolt-crash: no announcement, so the image of `S` is given at
the commit point itself, not at the hook step.) -/
abbrev kbStep.law (KB : Data → Data → IProp GF) (CV : Data → IProp GF) : Prop :=
  ∀ (Dl Dn S : Data), ⊢ KB Dl Dn -∗ CV S ==∗ KB (if S = Dn then Dl else Dn) S ∗ CV S

/-- **After a returned commit** (a fresh write transaction at `Dn`: the derived resync
`dbCrashKeep_close`; `dbCrashKeep_new`, which makes the record `(Dn, Dn)`): the payload drops the
fallback. Ghost-only (the server's raises its durable-index floor here). -/
abbrev kbSync.law (KB : Data → Data → IProp GF) : Prop :=
  ∀ (Dl Dn : Data), ⊢ KB Dl Dn ==∗ KB Dn Dn

end defs

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **The image rows T10 owes T7** (the former `memberCrash.memberImageRows` restated): the image facts
(`bkImg`), the backend file holding `D` under its name, and the snapshot counter's authority with B2's
row. (d6 (C), 2026-12-08; coordinator-E #84 7518699000) And the persisted-index floor's authority at most the
image's index (`pf ≤ idx D`, the lease's restart premise, `notes/lease-stage-b.md`: from the payload `srvKB` at
`(D, D)`). -/
def memberImageRowsR (k : SrvKN GF) (dd : GoString) (σ : StorContents) (i : w64)
    (A : List EntryModel) (D : backend.Data) (m : Membership) : IProp GF :=
  iprop(bkImg k.γ k.ρo i A D m ∗ backend.fileHolds (config.backendPathOf dd) D ∗
    (∃ c : Nat, snapRowB2 k.γ dd σ i k.γd c ∗ monoNatAuthOwn k.γm 1 c) ∗
    (∃ pf : Nat, monoNatAuthOwn k.γpf 1 pf ∗ ⌜pf ≤ uint.nat i⌝))

end rows

section image
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **The stored term of data whose meta `term` key is `encMeta t`** is `t`. -/
theorem metaTermOf_encMeta {D : backend.Data} {t : w64}
    (h : dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes = encMeta t) : metaTermOf D = t := by
  unfold metaTermOf
  rw [h]
  unfold encMeta
  by_cases h0 : t = W64 0
  · subst h0; simp
  · simp only [h0, ↓reduceIte]
    rw [List.take_of_length_le (Nat.le_of_eq (u64Be_length _)), beToU64_u64Be]

/-- **The crash image's committed-pair row from the backend's term row** (keepfix (c)): at a server raft
names' start with nothing before it (`ai0 = 0`, `pre = []`), the stored pair `(i, metaTermOf D)` of data
whose term row is `A`'s (`bkTermRow`) is a committed entry, or `i = 0` (`A = []`). -/
theorem bkTermRow_pair (γ : ServerRaftNames) (A : List EntryModel) (D : backend.Data) (i : w64)
    (hai : γ.ai0 = W64 0) (hpre : γ.pre = []) (hi : uint.Z i = uint.Z γ.ai0 + A.length)
    (ht : bkTermRow A D) :
    srvRLogLb (GF := GF) γ A ⊢ ⌜i = W64 0⌝ ∨ srvCIPair γ.raft.cl i (metaTermOf D) := by
  rcases List.eq_nil_or_concat A with rfl | ⟨L, e, rfl⟩
  · iintro -
    ileft; ipureintro
    rw [hai] at hi
    simp at hi
    word
  · rw [List.concat_eq_append] at ht ⊢
    iintro #HA
    ihave #Hp := srvRLogLb_ciPair γ L e (by rw [hai, hpre]; simp) $$ HA
    iunfold srvRLogLb at HA
    icases HA with ⟨-, %hW⟩
    have h1 := (hW L.length e (by simp)).1
    have hidx : e.index = i := by
      rw [hai] at h1 hi
      simp at h1 hi
      word
    have ht' := metaTermOf_encMeta (ht e (by simp))
    iright
    rw [← hidx, ht']
    iexact Hp

/-- **The crash image** (`srvCrashImageAt`) at the fresh registry `r'`, from raft's durable state (T2), T10's
image rows (`memberImageRowsR`: the committed-pair row from its term row, `bkTermRow_pair`), the WAL's files
(T5), the snapshot directory's invariant with its crash token (T6; D-T7-2) and the fresh registry's
authority (the former `memberCrash.crashImage_of` over T10's rows). -/
theorem crashImage_ofR (k : SrvKN GF) (id : w64) (dd : GoString) (r' : GName) (S : RaftState)
    (σ : StorContents) (l : List LogEntry) (i : w64) (A : List EntryModel) (D : backend.Data)
    (m : Membership) (W' : WalFs.WalGS GF) (Hc : WalHist)
    (hρ : k.ρo.rd.raft = ⟨k.γ, [], W64 0⟩) (hc0 : k.ρo.rd.kv.c0 = W64 0)
    (hdir : k.h.dir = srvWalDirOf dd) (hsl : k.γ.snapLoc id = some k.γd) :
    memberCrash.memberDurOut k.γ id k.νk S σ l ∗ memberImageRowsR k dd σ i A D m ∗
      walFilesC { k.h.toWalA with W := W' } id k.cid σ Hc true ∗
      walDanglingValid k.γ.cl (k.γ.snapLoc id) Hc ∗
      snapDirKeep (config.snapDirOf dd) k.γd (srvImageM k.γ)
        (fun j => monoNatLbOwn k.γm (uint.nat j + 1)) ∗
      -- (F1 option 2, 2026-12-04) and the restart prefix's handle (`snapDir_crash.law`'s)
      snapDirPre (config.snapDirOf dd) k.γd (srvImageM k.γ)
        (fun j => monoNatLbOwn k.γm (uint.nat j + 1)) ∗
      ghostMapAuth r' 1 (∅ : GMap Loc MemStorNamesRec) ⊢
    srvCrashImageAt { k.γ with reg := r' }
      { k.ρo with rd := { k.ρo.rd with raft := ⟨{ k.γ with reg := r' }, [], W64 0⟩ } } id dd S σ i A D m ∅ := by
  have e1 : srvRLogLb (GF := GF) ⟨k.γ, [], W64 0⟩ A ⊢
      srvRLogLb ({ k.ρo with rd := { k.ρo.rd with raft := ⟨{ k.γ with reg := r' }, [], W64 0⟩ } } : ReqNames).rd.raft
        A := .rfl
  have e2 : ghostMapAuth (GF := GF) r' 1 (∅ : GMap Loc MemStorNamesRec) ⊢
      (letI : MemStorReg GF := ⟨({ k.γ with reg := r' } : SrvRaft).reg⟩; memStorRegAuth ∅) := .rfl
  have e3 : snapDirKeep (GF := GF) (config.snapDirOf dd) k.γd (srvImageM k.γ)
        (fun j => monoNatLbOwn k.γm (uint.nat j + 1)) ⊢
      snapDirKeep (config.snapDirOf dd) k.γd
        (srvImageM { k.γ with reg := r' })
        (fun j => monoNatLbOwn k.γm (uint.nat j + 1)) := .rfl
  have e3p : snapDirPre (GF := GF) (config.snapDirOf dd) k.γd (srvImageM k.γ)
        (fun j => monoNatLbOwn k.γm (uint.nat j + 1)) ⊢
      snapDirPre (config.snapDirOf dd) k.γd
        (srvImageM { k.γ with reg := r' })
        (fun j => monoNatLbOwn k.γm (uint.nat j + 1)) := .rfl
  have e4 : ∀ c, snapRowB2 (GF := GF) k.γ dd σ i k.γd c ⊢
      snapRowB2 ({ k.γ with reg := r' } : SrvRaft) dd σ i k.γd c := fun _ => .rfl
  unfold memberCrash.memberDurOut memberImageRowsR bkImg srvCrashImageAt wal.crashImageR
  rw [hρ]
  iintro ⟨⟨HrS, Hvac, %hp, Hsc, -, Hl⟩, ⟨⟨#HA, %hi, Hmv, #Hrk, #Hconf, Hcw⟩, Hfh, ⟨%c, Hrow, Hauth⟩, -⟩, Hwf, Hdg,
    Hinv, Hpre, Hreg⟩
  obtain ⟨hS, hb, hag, hrf⟩ := hp
  obtain ⟨hi1, hi2, hi3, hi4⟩ := hi
  ihave #Hpair := bkTermRow_pair ⟨k.γ, [], W64 0⟩ A D i rfl rfl hi1 hi4 $$ HA
  isplitl [Hvac]; · iexact Hvac
  isplitl [HrS]; · iexact HrS
  isplitr; · ipureintro; exact ⟨rfl, hc0⟩
  isplitr; · iapply e1; iexact HA
  isplitr; · ipureintro; exact ⟨hi1, hi2, hi3⟩
  isplitl [Hmv]; · iexact Hmv
  isplitr; · iexact Hpair
  -- (cindex step 2, T6, (b2)) the crashed backend's raft-term key certified: the image's own row (`bkImg`)
  isplitr; · iexact Hrk
  isplitr; · iexact Hconf
  isplitl [Hcw]; · iexact Hcw
  isplitl [Hsc Hl]
  · isplitr
    · ipureintro; exact ⟨hS, hrf⟩
    isplitl [Hsc]; · iexact Hsc
    iexists l
    isplitl [Hl]; · iexact Hl
    ipureintro; exact ⟨hb, hag⟩
  isplitl [Hreg]; · iapply e2; iexact Hreg
  isplitl [Hwf Hfh Hdg]
  · iexists Hc
    isplitl [Hwf Hfh]
    · iunfold srvFilesCH
      isplitl [Hwf]
      · iexists { k.h.toWalA with W := W' }, k.cid
        isplitr; · ipureintro; exact hdir
        iexact Hwf
      iexact Hfh
    iexact Hdg
  iexists k.γd, k.γm, c
  isplitr; · ipureintro; exact hsl
  isplitl [Hrow]; · iapply e4; iexact Hrow
  isplitl [Hinv]; · iapply e3; iexact Hinv
  isplitl [Hpre]; · iapply e3p; iexact Hpre
  iexact Hauth

end image

/-- **The backend's path fits when the snapshot directory's index files' paths do** (`srvKNOk`'s last fact;
`memberBackend.law`'s premise, K-5). -/
theorem pathFits_backendPathOf_of_snapDB [GooseExts] {dd : GoString}
    (h : ∀ i, PathFits (snap.snapDBPath (config.snapDirOf dd) i)) :
    PathFits (config.backendPathOf dd) := by
  have h0 := h (W64 0)
  rw [bootSnap.snapDBPath_child] at h0
  rw [bootSnap.backendPathOf_child]
  have hl := h0.1
  simp only [child, List.length_append, List.length_cons, bootSnap.snapDBName_length] at hl
  refine Fs.pathFits_child (fun q hq hq256 => h0.2 q (hq.trans (List.prefix_append _ _).isInfix) hq256)
    (by decide) ?_
  have : (go!"db" : GoString).length = 2 := by decide
  omega

section keep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **T10's law for T7** (replaces `memberImage.law`, `memberDbNamed.law` and T7's own `dbCrash`
step), in two phases (restated 2026-12-01, decided by etcd-grove-03, `notes/etcd-crash-t7.md` § "MG-4": the
one-step statement took the crash rest before any file was taken together with the new generation's claims,
which come only after the tree is taken; same content). **First phase**, from the run's backend keep `KeepB`
(T10's crash-aware invariant holding the record `dbCrashKeep`, its payload `bkPayload`, the durable name of
`db` and the snapshot counter's authority), the generation's `crashed` and the crash rest before any file was
taken: the inode `i0` the crashed tree names `db`, taken out of the crash rest (bbolt's `dbCrash` inside,
under the crash premise: `etcdCQ`'s first conjunct `bbolt.BoltCrashDb`, `backend.dbCrash`'s since the port to `lean`), and
the second phase. **Second phase**, from raft's durable outputs (`memberDurOut`, for `σ`) and the new
generation's claim on `db`, shares of the snapshot directory's path and call permission, and (K-5, 2026-12-03,
decided by etcd-grove-03; `notes/etcd-crash-t7.md` § "K-5") the new generation's file-system invariants
`osInv ∗ osSharedInv k.h.R` and the fit of the backend's path (what `fileHolds` at the new generation needs
beside the claim): the image rows at some index `i`, raft's state back. (hF0e D1, 2026-12-07) With the first image
committed (`γi` shot, which a restart's rows hold): the open keep's payload `srvKBF` has a first start's boot window
too, which no image is. -/
abbrev memberBackend.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepB : GooseLocalGS GF → SrvKN GF → IProp GF) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Hist) (k : SrvKN GF) (Q : OsState → OsState → Prop),
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
    ⊢ KeepB L k -∗ dghostVar k.γi DFrac.discard true -∗ crashed (hC := L.goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [] false V' ={⊤}=∗
      ∃ i0 : Ino, ⌜V'.now.entry k.J go!"db" = some (.file i0)⌝ ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L'))
          [i0] false V' ∗
        ∀ (S : RaftState) (σ : StorContents) (l : List LogEntry) (q qc : Qp),
          memberCrash.memberDurOut (hG := ⟨G, etcd_dist.atCtx L⟩) k.γ id k.νk S σ l -∗
          osPathS (L := etcd_dist.atCtx L') k.h.R (config.snapDirOf cfg.DataDir') (DFrac.own q) k.J -∗
          osCallPerm (L := etcd_dist.atCtx L') (callKey k.h.R (config.snapDirOf cfg.DataDir')) qc -∗
          osNames (L := etcd_dist.atCtx L') k.J (.only [go!"db"]) (DFrac.own 1)
            (namesOf V' k.J (.only [go!"db"])) -∗
          osInv (L := etcd_dist.atCtx L') -∗ osSharedInv (L := etcd_dist.atCtx L') k.h.R -∗
          ⌜PathFits (config.backendPathOf cfg.DataDir')⌝ ={⊤}=∗
          ∃ (i : w64) (A : List EntryModel) (D : backend.Data) (m : Membership),
            memberCrash.memberDurOut (hG := ⟨G, etcd_dist.atCtx L⟩) k.γ id k.νk S σ l ∗
            memberImageRowsR (hG := ⟨G, etcd_dist.atCtx L'⟩) k cfg.DataDir' σ i A D m

/-- (B4 S24, 2026-12-04, etcd-grove-03's decision 2) **T10's law at a first start's crash, first phase only**
(`memberBackend.law`'s first phase, without the second, which needs raft's durable outputs a crash before raft's
durability moved does not have): from the backend keep `KeepB` at the old generation `L`, its `crashed` and the crash
rest before any file was taken, the inode `i0` the crashed tree names `db` in the snapshot directory `k.J`, taken
out of the crash rest; the file at the new generation durable at some data `D'`, or (hF0e D1, 2026-12-07: a first
start's crash inside `Open`'s `init`, which the open keep's payload `srvKBF` no longer refutes) at `D' = ∅` the bytes
`init` left (`bbolt.fileInitC`, as `bbolt.fileHoldsMDurCI`'s second arm); and
back, the old generation's shared mode on the run's roots and its claim on the name `db` (for the data directory's
crash, which reads `k.J`'s other names). Proved for both backend keeps (`BackendKeep.lean`: `memberBackendF_law_KeepB`,
`memberBackendF_law_KeepBc`). (hNS H7, T2, 2026-12-08, coordinator-E #84 7503227451) The claim at some fraction `dq`
(was `own 1`): the keeps hold half of it (`srvDbName`), and no user needs the whole (ledger "hNS H7 T2"). -/
abbrev memberBackendF.law (KeepB : GooseLocalGS GF → SrvKN GF → IProp GF) : Prop :=
  ∀ (L L' : GooseLocalGS GF) (V' : Hist) (k : SrvKN GF) (Q : OsState → OsState → Prop),
    (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
    ⊢ KeepB L k -∗ crashed (hC := L.goose_crashGS) -∗
      crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [] false V' ={⊤}=∗
      ∃ (i0 : Ino) (D' : Data), ⌜V'.now.entry k.J go!"db" = some (.file i0)⌝ ∗
        crashRest Q (gooseOsGS (L := etcd_dist.atCtx L)) (gooseOsGS (L := etcd_dist.atCtx L')) [i0] false V' ∗
        (fileHoldsMDur (hG := ⟨G, etcd_dist.atCtx L'⟩) i0 D' ∨
          (⌜D' = ∅⌝ ∗ bbolt.fileInitC (hG := ⟨G, etcd_dist.atCtx L'⟩) i0)) ∗
        osSharedInv (L := etcd_dist.atCtx L) k.h.R ∗
        ∃ (dq : DFrac) (h : NamesH), osNames (L := etcd_dist.atCtx L) k.J (.only [go!"db"]) dq h

end keep

end bkImage
end EtcdGrove
end Perennial
