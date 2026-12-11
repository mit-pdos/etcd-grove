/- Lean-first (no Rocq counterpart).

**B8 over the real image: `αd` with the key-value state read from the backend's buckets** (milestone 2; K3 row B8,
`notes/crash-dev/obligations.md`; `notes/crash-dev/kveq.md`, "B8"). Beside milestone 1's `dataOf`/`dataAOf`
(`skel/Maps.lean`, over `skelP`), the same maps over `skelPR` (`skel/KVImg.lean`):

* `kvImgIn D k` (I-B): the backend data `D` holds the log-derived state `k`: its auth buckets decode to `k.au`
  (`authBucketsAt`, what `NewAuthStore` reads), its `Key` bucket and compaction records are mvcc's image of a log
  `L` at compaction revision `k.crev` (`snap.imageOk`, what `restore()` reads) with `k.st` `L`'s current state and
  `k.rev` its length, its `lease` bucket holds a record exactly at `k.live`'s ids (`leaseKey`, what the lessor's
  `initAndRecover` reads), and its meta bucket's primary claim decodes to `k.claim` (`claimNum`).
* `kvOfData D`: the state `D` holds. A pre-`Create` backend (`bkPreImageU`, I-F) holds the server's start state (a
  boot over it creates the buckets: `NewAuthStore`, `bootstrap.go:322-345`); any other the state `kvImgIn` decodes,
  chosen (`Classical.choose`), or the start state if none does.
* `dataOfR confOf D` (B8, `αd`'s pointwise part): the stored consistent index (`metaIdx`, as milestone 1), the
  datum `(kvOfData D, bkPreImageU D)`, the ConfState `confOf D` (a parameter, as `confAt` is: rows outside B8's KV
  part).
* `dataAOfR`: the directory pointwise, and its laws for `DA.removed`, `openStep`, `DA.fresh`; the empty backend is
  pre-`Create` and a boot stage.

Left (not assumed anywhere): that `kvImgIn` is functional (`kvImgIn D k → kvImgIn D k' → k = k'`), which the image
law `Img C (dataOfR D)` from the image certificate needs, and the certificate's `kvImgIn` (from `bkImg`'s rows).

Defs tier: definitions and pure lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.KVImg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RestLease
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreChunks
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BucketLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (WalMeta)

section pure
variable [GooseExts]

/-- **The server's start state in `KVImg`** (I-B; `srvImageOn`'s start: the auth state `NewAuthStore` leaves, mvcc's
two empty revisions, no lease, no compaction, claim `0`). -/
def kvStart : KVImg := kvImgOf (srvAuthSt0, [[], []], []) (-1) (W64 0)

/-- **`D` holds the log-derived state `k`** (I-B: what a boot over `D` reads back; see the module docstring). -/
def kvImgIn (D : backend.Data) (k : KVImg) : Prop :=
  authBucketsAt k.au D ∧
  (∃ (L : mvcc.Log) (u : Bool), mvcc.snap.imageOk D L k.crev u ∧ k.st = mvcc.stateAfter L ∧ k.rev = L.length) ∧
  (∀ i, k.live i ↔ backend.dget D mvcc.leaseName (apply.leaseKey i) ≠ none) ∧
  k.claim = claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
    go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)

open Classical in
/-- **The log-derived state a backend holds** (I-B, I-F; see the module docstring). -/
def kvOfData (D : backend.Data) : KVImg :=
  if bkPreImageU D then kvStart
  else if h : ∃ k, kvImgIn D k then Classical.choose h else kvStart

/-- A pre-`Create` backend holds the start state (I-F, `bootstrap.go:322-345`). -/
theorem kvOfData_pre {D : backend.Data} (h : bkPreImageU D) : kvOfData D = kvStart := by
  unfold kvOfData; split
  · rfl
  · contradiction

/-- Any other backend holds a state it decodes to, when one exists (I-B). -/
theorem kvOfData_in {D : backend.Data} (hp : ¬ bkPreImageU D) (h : ∃ k, kvImgIn D k) :
    kvImgIn D (kvOfData D) := by
  unfold kvOfData; split
  · contradiction
  · exact Classical.choose_spec h

/-- **K1's parameters for B8** (`skelPR` at the server's chain and start, the WAL's metadata `WalMeta` as
milestone 1's `skelP`; `Conf`/`confAt` parameters). -/
abbrev skelPB (Conf : Type) (confAt : List LogEntry → Conf) : Skel.Model.Params :=
  skelPR (apply.alarmChain true false false) (srvAuthSt0, [[], []], []) Conf WalMeta confAt

/-- **A backend's data in K1's terms over the real image** (B8; I-B: `cindex.go:92-99`, the buckets a boot reads;
I-F: the pre-`Create` flag, D3-13): see the module docstring. -/
def dataOfR {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf) (D : backend.Data) :
    Skel.Model.Data (skelPB Conf confAt) :=
  ⟨uint.nat (metaIdx D), (kvOfData D, bkPreImageU D), confOf D⟩

/-- **`αd` over the real image** (B8; I-B, I-S; `bootstrap.go:302-345`, `tx.go:615-624`, `snap/db.go:39-80`,
`backend.go:66-79`): every backend held, pending or received through `dataOfR`, the rename as it is. -/
def dataAOfR {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf) (d : DA) :
    Skel.Model.DataAbs (skelPB Conf confAt) :=
  ⟨d.db.map (dataOfR confOf), d.pend.map (dataOfR confOf), fun j => (d.snaps.lookup j).map (dataOfR confOf), d.ren⟩

variable {Conf : Type} {confAt : List LogEntry → Conf} (confOf : backend.Data → Conf)

@[simp] theorem dataAOfR_db (d : DA) : (dataAOfR (confAt := confAt) confOf d).db = d.db.map (dataOfR confOf) := rfl
@[simp] theorem dataAOfR_pend (d : DA) :
    (dataAOfR (confAt := confAt) confOf d).pend = d.pend.map (dataOfR confOf) := rfl
@[simp] theorem dataAOfR_snaps (d : DA) (j : Nat) :
    (dataAOfR (confAt := confAt) confOf d).snaps j = (d.snaps.lookup j).map (dataOfR confOf) := rfl
@[simp] theorem dataAOfR_ren (d : DA) : (dataAOfR (confAt := confAt) confOf d).ren = d.ren := rfl

/-- The empty directory's image is K1's empty one (B8, the `fresh` law; `DA.fresh`). -/
theorem dataAOfR_fresh : dataAOfR (confAt := confAt) confOf DA.fresh = Skel.Model.DataAbs.empty _ := rfl

/-- `removeBackendDurably`'s result holds no backend (B8, the `removed` law; `bootstrap.go:302-320`). -/
theorem dataAOfR_removed (d : DA) :
    dataAOfR (confAt := confAt) confOf (DA.removed d) =
      { dataAOfR (confAt := confAt) confOf d with db := .none, pend := .none, ren := .none } := rfl

/-- `bootstrapBackend`'s step (B8, the `openStep` law; `bootstrap.go:322-345`): a missing backend becomes
`dataOfR ∅`, pre-`Create`; an existing one stays. -/
theorem dataAOfR_openStep (d : DA) :
    dataAOfR (confAt := confAt) confOf (openStep d) = match d.db with
      | .none => { dataAOfR (confAt := confAt) confOf d with db := .some (dataOfR confOf ∅) }
      | .some _ => dataAOfR (confAt := confAt) confOf d := by
  unfold openStep; cases d.db <;> rfl

/-- The empty backend is pre-`Create` (B8, I-F; `bootstrap.go:333-337`, `openStep`). -/
theorem bkPreImageU_empty : bkPreImageU (∅ : backend.Data) := Or.inl rfl

/-- The empty backend is pre-`Create` in K1's terms (B8, I-F; `bootstrap.go:333-337`): index 0 and the start
state. -/
theorem preCreate_dataOfR_empty :
    Skel.Model.preCreate (skelPB Conf confAt) (dataOfR confOf (∅ : backend.Data)) :=
  ⟨by simp [dataOfR, metaIdx_empty], bkPreImageU_empty, kvOfData_pre bkPreImageU_empty⟩

/-- **I-F's pre-`Create` class through `dataOfR` is `bkPreImageU`** (B8, D3-13; what `bootstrapBackend.spec`'s
first-start arm needs). -/
theorem preCreate_dataOfR {D : backend.Data}
    (h : Skel.Model.preCreate (skelPB Conf confAt) (dataOfR confOf D)) : bkPreImageU D :=
  h.2.1

/-- A pre-`Create` backend at index 0 is pre-`Create` in K1's terms (B8, I-F). -/
theorem preCreate_dataOfR_of {D : backend.Data} (hp : bkPreImageU D) (hi : uint.nat (metaIdx D) = 0) :
    Skel.Model.preCreate (skelPB Conf confAt) (dataOfR confOf D) :=
  ⟨hi, hp, kvOfData_pre hp⟩

/-- The empty backend is a boot stage (B8; `bootstrap.go:333-337`, `openStep`). -/
theorem bootStage_dataOfR_empty :
    Skel.Model.bootStage (skelPB Conf confAt) (dataOfR confOf (∅ : backend.Data)) :=
  ⟨(preCreate_dataOfR_empty confOf).1, (preCreate_dataOfR_empty confOf).2.2⟩

/-- The backends `αd` holds are `dataOfR` of the real ones (B8). -/
theorem durOut_dataAOfR {d : DA} {D : Skel.Model.Data (skelPB Conf confAt)} :
    Skel.Model.durOut _ (dataAOfR confOf d) D ↔ ∃ D0, (d.db = .some D0 ∨ d.pend = .some D0) ∧ D = dataOfR confOf D0 := by
  simp only [Skel.Model.durOut, dataAOfR_db, dataAOfR_pend, Option.map_eq_some_iff]
  constructor
  · rintro (⟨D0, h, rfl⟩ | ⟨D0, h, rfl⟩)
    · exact ⟨D0, .inl h, rfl⟩
    · exact ⟨D0, .inr h, rfl⟩
  · rintro ⟨D0, h | h, rfl⟩
    · exact .inl ⟨D0, h, rfl⟩
    · exact .inr ⟨D0, h, rfl⟩

/-! ## What the bytes determine without decoding a value (B8; the uniqueness of `kvImgIn`, its unconditional part)

The revision, the compaction revision, the live lease ids and the claim of a backend are functions of its bytes. The
current state and the auth state are too once the encodings `kvEncode`/`userEncode`/`roleEncode` are injective
(pending E: `notes/crash-dev/kveq.md`, "B8"); nothing here assumes it. -/

/-- A compaction record's bytes determine it (`RevToBytes` is injective, `revBytes_inj`). -/
theorem recBytes_inj {x y : Option w64} (h : mvcc.recBytes x = mvcc.recBytes y) : x = y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some b => simp [mvcc.recBytes] at h
  | some a => cases y with
    | none => simp [mvcc.recBytes] at h
    | some b =>
      simp only [mvcc.recBytes, Option.map_some, Option.some.injEq] at h
      have := (mvcc.revBytes_inj _ _ _ _ h).2
      cases this; rfl

/-- `revCode` is injective (the sub-revision is below `2 ^ 64`). -/
theorem revCode_inj {a b : mvcc.Rev} (h : mvcc.revCode a = mvcc.revCode b) : a = b := by
  unfold mvcc.revCode at h
  have ha := a.sub.isLt
  have hb := b.sub.isLt
  have hm : a.main.toNat = b.main.toNat := by omega
  have hs : a.sub.toNat = b.sub.toNat := by omega
  cases a; cases b
  simp only at hm hs
  rw [BitVec.eq_of_toNat_eq hm, BitVec.eq_of_toNat_eq hs]

/-- Two lists of entries sorted by revision, with the same revisions, end at the same revision. -/
theorem getLast_rev_eq {l l' : List mvcc.KvEnt}
    (hs : l.Pairwise (fun e e' => mvcc.revCode e.rev < mvcc.revCode e'.rev))
    (hs' : l'.Pairwise (fun e e' => mvcc.revCode e.rev < mvcc.revCode e'.rev))
    (h1 : ∀ e ∈ l, ∃ e' ∈ l', e'.rev = e.rev) (h2 : ∀ e' ∈ l', ∃ e ∈ l, e.rev = e'.rev) :
    l.getLast?.map (·.rev) = l'.getLast?.map (·.rev) := by
  cases hl : l.getLast? with
  | none =>
    have hl0 : l = [] := List.getLast?_eq_none_iff.1 hl
    cases hl' : l'.getLast? with
    | none => rfl
    | some f =>
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl'
      obtain ⟨e, he, -⟩ := h2 f (by simp)
      rw [hl0] at he; cases he
  | some e =>
    have he : e ∈ l := by obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl; simp
    obtain ⟨e', he', hee'⟩ := h1 e he
    cases hl' : l'.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff.1 hl'] at he'; cases he'
    | some f =>
      have hf : f ∈ l' := by obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hl'; simp
      obtain ⟨g, hg, hgf⟩ := h2 f hf
      have c1 : mvcc.revCode f.rev ≤ mvcc.revCode e.rev := by
        rcases mvcc.pairwise_getLast hs hg hl with h | h
        · subst h; simp [hgf]
        · rw [← hgf]; exact Nat.le_of_lt h
      have c2 : mvcc.revCode e.rev ≤ mvcc.revCode f.rev := by
        rcases mvcc.pairwise_getLast hs' he' hl' with h | h
        · subst h; simp [hee']
        · rw [← hee']; exact Nat.le_of_lt h
      simp only [Option.map_some, Option.some.injEq]
      exact revCode_inj (Nat.le_antisymm c2 c1)

/-- The entries an image's `Key` bucket holds have the revisions the bucket's keys say. -/
theorem image_ents_revs {D : backend.Data} {L L' : mvcc.Log} {ents ents' : List mvcc.KvEnt}
    (hb : mvcc.LogB L) (hb' : mvcc.LogB L') (hs : ents.Sublist (mvcc.logEnts L 0 L.length))
    (hs' : ents'.Sublist (mvcc.logEnts L' 0 L'.length))
    (hk : ∀ k, backend.dget D mvcc.keyName k = (mvcc.bucketOfEnts ents).lookup k)
    (hk' : ∀ k, backend.dget D mvcc.keyName k = (mvcc.bucketOfEnts ents').lookup k) :
    ∀ e ∈ ents, ∃ e' ∈ ents', e'.rev = e.rev := by
  intro e he
  have h1 : (mvcc.bucketOfEnts ents).lookup (mvcc.revBytes e.rev e.tomb) = some (mvcc.kvEncode e.kv) :=
    (mvcc.bucketOfEnts_lookup_iff L hb hs _ _).2 (List.mem_map.2 ⟨e, he, rfl⟩)
  rw [← hk, hk'] at h1
  obtain ⟨e', he', hp⟩ := List.mem_map.1 ((mvcc.bucketOfEnts_lookup_iff L' hb' hs' _ _).1 h1)
  exact ⟨e', he', (mvcc.revBytes_inj _ _ _ _ (congrArg Prod.fst hp)).2⟩

/-- **An image's bytes determine its compaction revision and its log's length** (B8; I-B: what `restore()` reads,
`kvstore.go:330-391`: the compaction records and the last surviving revision). -/
theorem imageOk_crev_len {D : backend.Data} {L L' : mvcc.Log} {c c' : Int} {u u' : Bool}
    (h : mvcc.snap.imageOk D L c u) (h' : mvcc.snap.imageOk D L' c' u') :
    c = c' ∧ L.length = L'.length := by
  obtain ⟨rc, ents, hk, hfin, hsch, -, -, hcut, hrc, -, hmax, hb, -, -⟩ := h
  obtain ⟨rc', ents', hk', hfin', hsch', -, -, hcut', hrc', -, hmax', hb', -, -⟩ := h'
  have hrr : rc = rc' := by
    have e1 := recBytes_inj (hfin.symm.trans hfin')
    have e2 := recBytes_inj (hsch.symm.trans hsch')
    cases rc; cases rc'; simp only at e1 e2; subst e1; subst e2; rfl
  subst hrr
  refine ⟨hrc.symm.trans hrc', ?_⟩
  have hsrt := ((mvcc.logEnts_codes_sorted L hb.1 hb.2 0 L.length).sublist hcut.1)
  have hsrt' := ((mvcc.logEnts_codes_sorted L' hb'.1 hb'.2 0 L'.length).sublist hcut'.1)
  have hlast := getLast_rev_eq hsrt hsrt' (image_ents_revs hb hb' hcut.1 hcut'.1 hk hk')
    (image_ents_revs hb' hb hcut'.1 hcut.1 hk' hk)
  have hr : mvcc.restoreLastRev ents = mvcc.restoreLastRev ents' := by
    unfold mvcc.restoreLastRev
    cases h1 : ents.getLast? <;> cases h2 : ents'.getLast? <;> rw [h1, h2] at hlast <;> simp at hlast
    all_goals first
      | rfl
      | (simp only [hlast])
  rw [hr] at hmax
  omega

/-- **What a backend's bytes determine of the state it holds, without decoding a value** (B8): the revision, the
compaction revision, the live lease ids and the claim of any two states `kvImgIn` decodes agree. The current state
and the auth state: pending the encodings' injectivity (module docstring). -/
theorem kvImgIn_det {D : backend.Data} {k k' : KVImg} (h : kvImgIn D k) (h' : kvImgIn D k') :
    k.rev = k'.rev ∧ k.crev = k'.crev ∧ k.live = k'.live ∧ k.claim = k'.claim := by
  obtain ⟨-, ⟨L, u, hi, -, hr⟩, hl, hc⟩ := h
  obtain ⟨-, ⟨L', u', hi', -, hr'⟩, hl', hc'⟩ := h'
  obtain ⟨hcr, hlen⟩ := imageOk_crev_len hi hi'
  refine ⟨by rw [hr, hr', hlen], hcr, ?_, hc.trans hc'.symm⟩
  funext i
  exact propext ((hl i).trans (hl' i).symm)

/-- **Step 2's assembly** (B8): a backend whose mvcc image is of the log `s.2.1` at compaction revision `c`
(`snap.imageOk`, `mvccImage`'s pure part), whose auth buckets hold `s.1`, whose `lease` bucket holds a record exactly
at the ids of `s.2.2`, and whose claim decodes to `cl`, holds `kvImgOf s c cl`. What `bkImg`'s rows give: the
mvcc row at `kvModel γk A` and `crevOf γk A`; the auth row at `srvAuthSt0` only (`imageRestAt`), so `s.1 =
kvAuth γk A` needs `noAdminAbove` (`kvAuth_noAdmin`); the lease row (`bkRestAtNAL`) and the claim row at
`pre ++ A`, not `A`. -/
theorem kvImgIn_of {D : backend.Data} {s : OnState} {c : Int} {u : Bool} {cl : w64}
    (hm : mvcc.snap.imageOk D s.2.1 c u) (ha : authBucketsAt s.1 D)
    (hl : ∀ i, i ∈ s.2.2.ids ↔ backend.dget D mvcc.leaseName (apply.leaseKey i) ≠ none)
    (hc : cl = claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)) :
    kvImgIn D (kvImgOf s c cl) :=
  ⟨ha, ⟨s.2.1, u, hm, rfl, rfl⟩, hl, hc⟩

end pure

end Skel
end etcd_dist
end EtcdGrove
end Perennial
