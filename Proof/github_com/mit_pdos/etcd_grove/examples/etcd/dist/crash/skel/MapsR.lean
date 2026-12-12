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

Functional so far (D10, 2026-12-11): `rev`, `crev`, `live`, `claim` (`kvImgIn_det`, from the bytes) and `au`
(`kvImgIn_au_det`: the canonical form `noPwSub` and the encodings' injectivity). Left (not assumed anywhere): `st`,
the mvcc state (the `Key` bucket's entries, `kvEncode`'s injectivity, and that the compaction cut keeps each key's
latest entry), which the image law `Img C (dataOfR D)` from the image certificate needs. The certificate's `kvImgIn`:
`bkImg_kvImgIn`.

Defs tier: definitions and pure lemmas. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.KVImg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CindexBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.RestLease
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.SnapImage
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.RestoreChunks
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BucketLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.ImageReach
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendImage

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

/-- **Every user marked password-less is a user** (I-B: the buckets store `NoPassword` only inside a user's record,
so a mark on a name with no user is invisible to them; `delUser` drops the mark with the user, `auth/Steps.lean`).
The canonical form `kvImgIn` asks of its auth state, so the buckets determine it (`authBucketsAt_det`). -/
def noPwSub (st : auth.AuthState) : Prop := ∀ n, (st.noPwUsers.lookup n).isSome → (st.users.lookup n).isSome

theorem noPwSub_srvAuthSt0 : noPwSub srvAuthSt0 := by
  intro n h; simp [srvAuthSt0, auth.bump, auth.bootState] at h

/-- **The server's start state in `KVImg`** (I-B; `srvImageOn`'s start: the auth state `NewAuthStore` leaves, mvcc's
two empty revisions, no lease, no compaction, claim `0`). -/
def kvStart : KVImg := kvImgOf (srvAuthSt0, [[], []], []) (-1) (W64 0)

/-- **`D` holds the log-derived state `k`** (I-B: what a boot over `D` reads back; see the module docstring). -/
def kvImgIn (D : backend.Data) (k : KVImg) : Prop :=
  (authBucketsAt k.au D ∧ noPwSub k.au) ∧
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
    (hm : mvcc.snap.imageOk D s.2.1 c u) (ha : authBucketsAt s.1 D) (hn : noPwSub s.1)
    (hl : ∀ i, i ∈ s.2.2.ids ↔ backend.dget D mvcc.leaseName (apply.leaseKey i) ≠ none)
    (hc : cl = claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes)) :
    kvImgIn D (kvImgOf s c cl) :=
  ⟨⟨ha, hn⟩, ⟨s.2.1, u, hm, rfl, rfl⟩, hl, hc⟩

/-! ### The auth state the buckets hold (B8/D10: `kvImgIn`'s auth row is functional) -/

/-- **The auth buckets determine a canonical auth state** (I-B; the injectivity of `userEncode` on valid-UTF-8 roles
and of `roleEncode`, the trust-boundary axioms of E's ruling on #92; the revision a `uint64`, `authBucketsAt`'s
second conjunct). -/
theorem authBucketsAt_det {st st' : auth.AuthState} {D : backend.Data} (h : authBucketsAt st D)
    (h' : authBucketsAt st' D) (hn : noPwSub st) (hn' : noPwSub st') : st = st' := by
  obtain ⟨⟨-, hen, hrev, hU1, hU2, hR1, hR2⟩, hb⟩ := h
  obtain ⟨⟨-, hen', hrev', hU1', hU2', hR1', hR2'⟩, hb'⟩ := h'
  have hE : st.enabled = st'.enabled := hen.symm.trans hen'
  have hRv : st.revision = st'.revision := by
    rw [hrev] at hrev'
    have e := congrArg beToU64 (Option.some.inj hrev')
    rw [beToU64_u64Be, beToU64_u64Be] at e
    have nat_of : ∀ j : Nat, j < 2 ^ 64 → uint.nat (W64 (j : Int)) = j := by
      intro j hj
      show BitVec.toNat (BitVec.ofInt 64 (j : Int)) = j
      rw [BitVec.toNat_ofInt]
      have : (j : Int) < 2 ^ 64 := by exact_mod_cast hj
      omega
    have := congrArg (fun x : w64 => uint.nat x) e
    rw [nat_of _ hb, nat_of _ hb'] at this
    exact this
  -- one user's record, from either state
  have hUs : ∀ n, st.users.lookup n = st'.users.lookup n ∧ st.noPw n = st'.noPw n ∨
      ((st.users.lookup n).isSome = false ∧ (st'.users.lookup n).isSome = false) := by
    intro n
    cases hv : (authDataOf D).users.lookup n with
    | none =>
      right
      have a := hU1 n; have b := hU1' n; rw [hv] at a b
      simp at a b
      exact ⟨by simpa using a, by simpa using b⟩
    | some v =>
      left
      obtain ⟨ur, rfl, -, hs, -, hp, hv8⟩ := hU2 n _ hv
      obtain ⟨ur', he, -, hs', -, hp', hv8'⟩ := hU2' n _ hv
      have := auth.userEncode_inj ur ur' hv8 hv8' he
      subst this
      exact ⟨hs.trans hs'.symm, hp.symm.trans hp'⟩
  have hUsers : st.users = st'.users := by
    apply GMap.ext; intro n
    rcases hUs n with ⟨e, -⟩ | ⟨a, b⟩
    · exact e
    · simp at a b; rw [a, b]
  have hNo : st.noPwUsers = st'.noPwUsers := by
    apply GMap.ext; intro n
    have key : (st.noPwUsers.lookup n).isSome = (st'.noPwUsers.lookup n).isSome := by
      rcases hUs n with ⟨-, e⟩ | ⟨a, b⟩
      · exact e
      · have x : (st.noPwUsers.lookup n).isSome = false := by
          cases c : (st.noPwUsers.lookup n).isSome
          · rfl
          · have := hn n c; rw [a] at this; cases this
        have y : (st'.noPwUsers.lookup n).isSome = false := by
          cases c : (st'.noPwUsers.lookup n).isSome
          · rfl
          · have := hn' n c; rw [b] at this; cases this
        rw [x, y]
    cases c1 : st.noPwUsers.lookup n <;> cases c2 : st'.noPwUsers.lookup n <;> simp_all
  have hRoles : st.roles = st'.roles := by
    apply GMap.ext; intro n
    cases hv : (authDataOf D).roles.lookup n with
    | none =>
      have a := hR1 n; have b := hR1' n; rw [hv] at a b
      simp at a b
      rw [show st.roles.lookup n = none by simpa using a, show st'.roles.lookup n = none by simpa using b]
    | some v =>
      obtain ⟨rr, rfl, -, ps, hs, hps, -⟩ := hR2 n _ hv
      obtain ⟨rr', he, -, ps', hs', hps', -⟩ := hR2' n _ hv
      have := auth.roleEncode_injective he
      subst this
      rw [hs, hs', ← hps, ← hps']
  cases st; cases st'
  simp only at hE hRv hUsers hNo hRoles
  subst hE hRv hUsers hNo hRoles
  rfl

/-- **The auth state a backend holds is unique** (`authBucketsAt_det` at `kvImgIn`'s canonical form). -/
theorem kvImgIn_au_det {D : backend.Data} {k k' : KVImg} (h : kvImgIn D k) (h' : kvImgIn D k') : k.au = k'.au :=
  authBucketsAt_det h.1.1 h'.1.1 h.1.2 h'.1.2

/-- **(Risk 5, the index-0 boot data) A backend with the start's auth buckets, no key, no compaction record, no lease
record and no lease-primary claim holds the start state** (`kvStart`): what `NewServer`'s constructors leave at index
0 (the auth store's buckets at `bump bootState`, `authBucketsAt_after`; `mvcc.New`'s empty `Key` bucket; the
lessor's empty `lease` bucket; no claim, `cindex.go`), whatever else `Finalize` writes (membership, storage
version: no bucket `kvImgIn` reads). -/
theorem kvImgIn_start {D : backend.Data} (ha : authBucketsAt srvAuthSt0 D)
    (hk : ∀ k, backend.dget D mvcc.keyName k = none)
    (hs : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.schedKeyBytes = none)
    (hf : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName mvcc.finKeyBytes = none)
    (hl : ∀ i, backend.dget D mvcc.leaseName (apply.leaseKey i) = none)
    (hc : backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = none) :
    kvImgIn D kvStart :=
  kvImgIn_of (u := false) (mvcc.snap.imageOk_fresh D hk hs hf) ha noPwSub_srvAuthSt0
    (fun i => by simp [hl i, LeaseTable.ids]) (by rw [hc]; rfl)

/-! ### The lease row (B8 step 2): a leased rest image's `lease` bucket holds exactly the table's ids -/

/-- `leaseKey` is injective (`u64Le_inj`): a lease record's key names one id. -/
theorem leaseKey_inj {a b : w64} (h : apply.leaseKey a = apply.leaseKey b) : a = b :=
  u64Le_inj (List.reverse_inj.mp h)

/-- A bucket read through `dget`'s `bind` is the bucket (absent: empty) read. -/
theorem bind_lookup_getD (x : Option backend.BktData) (k : GoString) :
    x.bind (fun m => m.lookup k) = (x.getD ∅).lookup k := by
  cases x <;> rfl

/-- **The records `restLeasesWith` puts**: a record at `leaseKey i` after it is one of the ids', or was
there before. -/
theorem restLeasesWith_leaseKey (f : w64 → w64) (ids : List w64) (r : apply.RestM) (i : w64) :
    ((((apply.restLeasesWith f ids r).bk.lookup mvcc.leaseName).getD ∅).lookup (apply.leaseKey i) ≠ none) ↔
      i ∈ ids ∨ (((r.bk.lookup mvcc.leaseName).getD ∅).lookup (apply.leaseKey i) ≠ none) := by
  induction ids generalizing r with
  | nil => simp [apply.restLeasesWith]
  | cons id ids ih =>
    have e : apply.restLeasesWith f (id :: ids) r =
        apply.restLeasesWith f ids (apply.restGrantT id (f id) r) := rfl
    rw [e, ih]
    simp only [apply.restGrantT, apply.RestM.putIn, GMap.lookup_insert_eq_iff, ↓reduceIte,
      Option.getD_some]
    by_cases hk : apply.leaseKey id = apply.leaseKey i
    · have := leaseKey_inj hk; subst this; simp
    · have hne : id ≠ i := fun h => hk (h ▸ rfl)
      simp [hk, Ne.symm hne]

/-- **The lease row of a leased rest image** (`bkRestAtNAL`, the `lease` bucket a rest bucket outside the
auth ones): `D` holds a record at `leaseKey i` iff `i` is one of the table's ids (the rest model's own
`lease` bucket is empty, `restModel_lease`). -/
theorem dget_lease_of_restAtNAL {mt : w64} {T : LeaseTable} {c0 : w64} {b : List EntryM} {L : List EntryModel}
    {D : backend.Data} (h : bkRestAtNAL mt T c0 b L D) (i : w64) :
    backend.dget D mvcc.leaseName (apply.leaseKey i) ≠ none ↔ i ∈ T.ids := by
  obtain ⟨f, -, hD⟩ := h
  have hl := hD mvcc.leaseName (by decide) (by simp [auth.authBkts, mvcc.leaseName,
    go_etcd_io.etcd.server.v3.storage.schema.leaseName])
  unfold backend.dget
  rw [hl, bind_lookup_getD, restLeasesWith_leaseKey, restModel_lease]
  simp

/-- The `alarm` bucket is none of the auth ones nor the `lease` one, so adding it (`bkImg`'s index-0 arm) changes
neither the auth state the data holds nor its lease records. -/
theorem authBucketsAt_insert_alarm {st : auth.AuthState} {D : backend.Data}
    (h : authBucketsAt st (D.insert go!"alarm" ∅)) : authBucketsAt st D := by
  have e : authDataOf (D.insert go!"alarm" ∅) = authDataOf D := by
    unfold authDataOf
    simp only [GMap.lookup_insert_eq_iff]
    rfl
  unfold authBucketsAt at h ⊢
  rw [← e]; exact h

theorem dget_lease_insert_alarm (D : backend.Data) (k : GoString) :
    backend.dget (D.insert go!"alarm" ∅) mvcc.leaseName k = backend.dget D mvcc.leaseName k := by
  unfold backend.dget
  rw [GMap.lookup_insert_ne _ _ (by decide)]

/-- **(B8 step 2) The KV state a backend image holds** (`bkImg`'s pure rows: its rest row, in either arm, the
mvcc image's facts of the model of `A`, and the claim row): `D` holds the image of the start's auth state
`srvAuthSt0` (the rest row's auth buckets: equal to `kvAuth γk A` only below the first admin entry,
`noAdminAbove`), the model of `A`, the lease table and the claim of `pre ++ A`. -/
theorem kvImgIn_of_rest {γk : KVNames} {bl : List EntryM} {i : w64} {pre A : List EntryModel}
    {D : backend.Data} {c : Int} {u : Bool}
    (hr : imageRestAt γk bl i (pre ++ A) D ∨
      (i = W64 0 ∧ D.lookup go!"alarm" = none ∧ imageRestAt γk bl i (pre ++ A) (D.insert go!"alarm" ∅)))
    (hm : mvcc.snap.imageOk D (kvModel γk A) c u)
    (hc : claimNum (backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes) = kvClaim γk (pre ++ A)) :
    kvImgIn D (kvImgOf (srvAuthSt0, kvModel γk A, kvLeases γk (pre ++ A)) c (kvClaim γk (pre ++ A))) := by
  have hal : authBucketsAt srvAuthSt0 D ∧
      ∀ i, i ∈ (kvLeases γk (pre ++ A)).ids ↔ backend.dget D mvcc.leaseName (apply.leaseKey i) ≠ none := by
    rcases hr with ⟨-, -, hL, ha⟩ | ⟨-, -, -, -, hL, ha⟩
    · exact ⟨ha, fun i => (dget_lease_of_restAtNAL hL i).symm⟩
    · refine ⟨authBucketsAt_insert_alarm ha, fun i => ?_⟩
      rw [← dget_lease_insert_alarm]; exact (dget_lease_of_restAtNAL hL i).symm
  exact kvImgIn_of hm hal.1 noPwSub_srvAuthSt0 hal.2 hc.symm

end pure

section img
open Iris Iris.BI
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **(B8 step 2) A backend image holds a KV state** (`bkImg`'s rows through `kvImgIn_of_rest`, the mvcc image's
facts by `mvccImage_ok`): the start's auth state, the model of `A`, the lease table and claim of `pre ++ A`, at the
image's compaction revision. -/
theorem bkImg_kvImgIn (γ : SrvRaft) (ρ : ReqNames) (i : w64) (A : List EntryModel) (D : backend.Data)
    (m : Membership) :
    bkImage.bkImg (GF := GF) γ ρ i A D m ⊢
      ⌜kvImgIn D (kvImgOf (srvAuthSt0, kvModel ρ.rd.kv A, kvLeases ρ.rd.kv (ρ.rd.raft.pre ++ A))
        (crevOf ρ.rd.kv A) (kvClaim ρ.rd.kv (ρ.rd.raft.pre ++ A)))⌝ := by
  unfold bkImage.bkImg
  iintro ⟨-, %h, ⟨%u, Hm⟩, -, -⟩
  ihave %hm := mvcc.api.mvccImage_ok _ _ _ _ $$ Hm
  ipureintro
  obtain ⟨-, hr, -, hc, -⟩ := h
  exact kvImgIn_of_rest hr hm hc

/-- **(B8 step 2) At theorem A's names a backend image holds the fold's image** (`kvFold γk A`'s): every crash
producer runs at `ρ.rd.raft = ⟨_, [], W64 0⟩` (`pre = []`: gap 2), and, in the first class (auth off, the KV
invariant's `γk.au = false → noAdminAbove`), the fold's auth state is the start's (`kvAuth_noAdmin`: gap 1, for the
first class only; `notes/crash-dev/kveq-auth-row.md`). -/
theorem bkImg_kvImgIn_fold (γ : SrvRaft) (ρ : ReqNames) (i : w64) (A : List EntryModel) (D : backend.Data)
    (m : Membership) (hpre : ρ.rd.raft.pre = []) (hna : noAdminAbove ρ.rd.kv.c0 A) :
    bkImage.bkImg (GF := GF) γ ρ i A D m ⊢
      ⌜kvImgIn D (kvImgOf (kvFold ρ.rd.kv A) (crevOf ρ.rd.kv A) (kvClaim ρ.rd.kv A))⌝ := by
  have e : kvFold ρ.rd.kv A = (srvAuthSt0, kvModel ρ.rd.kv A, kvLeases ρ.rd.kv A) := by
    rw [← kvAuth_noAdmin ρ.rd.kv A hna]; rfl
  rw [e]
  have h := bkImg_kvImgIn (GF := GF) γ ρ i A D m
  rw [hpre, List.nil_append] at h
  exact h

/-- **(D10, I-S) A received image holds the fold's state** (the network's image certificate `srvImageOn`, what the
snapshot directory's files carry, `fileOldG`'s `□ img i D`): some committed prefix `A` of the cluster's log at
`i`'s position, at a `KVNames` of the server's start (`c0 = 0`, the alarm chain, the empty log), and, in the first
class (no admin request above 0: S-AU, `kvAuth_noAdmin`; the auth row's canonical form needs it), the backend holds
`kvImgOf (kvFold γk A) …`. -/
theorem srvImageOn_kvImgIn (γ : SrvRaft) (i : w64) (D : backend.Data) :
    srvImageOn (GF := GF) γ i D ⊢
      ∃ (A : List EntryModel) (γk : KVNames), srvRLogLb (GF := GF) ⟨γ, [], W64 0⟩ A ∗
        ⌜γk.c0 = W64 0 ∧ γk.ch0 = apply.alarmChain true false false ∧ γk.log0 = [[], []] ∧
          uint.Z i = uint.Z (W64 0) + A.length ∧
          backend.dget D go_etcd_io.etcd.server.v3.storage.schema.metaName
            go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes = encMeta i ∧
          (noAdminAbove γk.c0 A → kvImgIn D (kvImgOf (kvFold γk A) (crevOf γk A) (kvClaim γk A)))⌝ := by
  unfold srvImageOn dbImageOn
  iintro ⟨⟨%γk, %hk, %A, %u, #Hl, %h, Hm⟩, -⟩
  ihave %hm := mvcc.api.mvccImage_ok _ _ _ _ $$ Hm
  iexists A, γk
  iframe Hl
  ipureintro
  obtain ⟨hc0, hch, hlog, -⟩ := hk
  obtain ⟨hi, ⟨hci, -, hL, ha⟩, -, hcl⟩ := h
  refine ⟨hc0, hch, hlog, hi, hci, fun hna => ?_⟩
  have e : kvFold γk A = (kvAuth γk A, kvModel γk A, kvLeases γk A) := rfl
  rw [e]
  have hau : kvAuth γk A = srvAuthSt0 := kvAuth_noAdmin γk A hna
  refine kvImgIn_of hm ha (by rw [hau]; exact noPwSub_srvAuthSt0) (fun j => ?_) ?_
  · have := (dget_lease_of_restAtNAL (L := [] ++ A) hL j).symm
    simpa using this
  · simpa using hcl.symm

end img

end Skel
end etcd_dist
end EtcdGrove
end Perennial
