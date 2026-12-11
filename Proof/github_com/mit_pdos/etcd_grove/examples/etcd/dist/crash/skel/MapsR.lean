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

end pure

end Skel
end etcd_dist
end EtcdGrove
end Perennial
