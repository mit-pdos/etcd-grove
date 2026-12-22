/-
**The restart window's vocabulary** (R2d' probe, A3–A5, 2026-11-06; `notes/restart-plan.md`,
"R2d' Scope (approved 2026-11-06)" and the R2d'a sections). Written as the probe's draft; since the
swap batches (R2d'a, 2026-11-06/07) frozen specs are written in its definitions (`srvRestR`,
`srvRestRp`, `kvBatchR`: `applyAll.specBatch`/`specSnapM`,
`applyEntries.specBatch`, `applySnapshot.specSnapM`, `apply.spec`, `applyEntryNormal.spec`), so
changing one is a spec change.
Lean-first (no Rocq counterpart).

At the etcd pin `673da07c8`, a restarted member's `apply` (`server.go:1922-1972`) sees the committed
entries from Go's start index `σ.b + 1` on; those at or below the backend's consistent index `i`
(`shouldApplyV3 = e.Index > ConsistentIndex()`, `server.go:1940`) are replayed v2-only:
`applyEntryNormal(e, false)` returns after `apply.Apply` without `Trigger` (`server.go:2002-2005`),
`applyConfChange(cc, ep, false)` skips the validation (`membership/cluster.go:306-309`), raft
(`server.go:2053-2059`) and the membership's writes (`AddMember`, `membership/cluster.go:402-424`).
The apply thread's ghost rows (the KV model, the applied index, the rest buckets, the view) stay at
the ghost log `ghostOf rp G` (`RestReplay.lean`) while Go's rows walk `G`.

* `srvRestRp`: the rest buckets during the replay (the ghost table's leases, an image `r` that the
  replays change in memory only); `srvRestR`: the replay arm while Go is inside the window, else
  `srvRest` (a first start's: `srvRestR_first`).
* `kvBatchR`: `kvBatch` over Go's log, with the backend's log `A₀` committed and the batch's `v3`
  the model's past the window.
* a replayed conf change is `applyConfChange.spec`'s `v3 = false` case (swap batch 1, 2026-11-06),
  a replayed normal entry `applyEntryNormal.spec`'s (Q23 (a), 2026-11-06).
* (restart3 A1, 2026-11-15) `winNoMergedSendR` and `srvSnapBagN`, `applyAll.specBatch`'s window rows,
  deleted: the fork's window guard defers a merge inside the replay window (A-g).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestPeers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvGoAttach
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApRes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyNormalOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftNode

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The rest buckets during the replay** (R2d' A4): `srvRestB`'s rows at the backend's
ghost log `A₀` (in a cluster that grants leases, its table's records, the lessor's half, the ids
ever), at an image `r` in place of `restModel` of `A₀`: the replayed entries change only the
in-memory members (`restEntryV2`; `apply/uber_applier.go:93-127` and `membership/cluster.go:467-496`
at the pin `673da07c8`, `UpdateAttributes(…, false)`). -/
def srvRestRpB (E : apply.AEnv GF) (γr : ReadNames) (A₀ : List EntryModel) (r : apply.RestM) :
    IProp GF :=
  if E.lg then iprop(srvRestAt E (appliedTable γr A₀) r ∗ srvEver E A₀) else E.RO r

theorem srvRestRpMB_lg_false (E : apply.AEnv GF) (γr : ReadNames) (A₀ : List EntryModel)
    (r : apply.RestM) (h : E.lg = false) : srvRestRpMB (GF := GF) E γr A₀ r = srvRestRpB E γr A₀ r := by
  unfold srvRestRpMB srvRestRpB; rw [h]; rfl

/-- (Lease timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) **The rest buckets during the replay**:
the rows `srvRestRpB` at the backend's log `A₀`, with the apply thread's half of the claim ghost at `A₀`'s claim
(`kvClaim` after the raft prefix; the replayed entries apply nothing to the backend, so the claim stays). -/
def srvRestRp (E : apply.AEnv GF) (γr : ReadNames) (A₀ : List EntryModel) (r : apply.RestM) : IProp GF :=
  iprop(srvRestRpB E γr A₀ r ∗ apply.claimHalf E (kvClaim γr.kv (γr.raft.pre ++ A₀)) ∗ srvTag E γr A₀)

/-- **The image after Go's log `G` inside the window** (R2d' A4): the rest model of the
backend's log `A₀` (`cluster.Recover`'s members, `bootstrap.go:255-273` at the pin `673da07c8`),
the entries Go replayed since its start index (`G.drop rp.b`) replayed v2-only on it. -/
def restReplay (γr : ReadNames) (k0 : Nat) (rp : RestartPt) (G : List EntryModel) : apply.RestM :=
  (G.drop rp.b).foldl (fun r m => restEntryV2 m r)
    (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀))

/-- **The apply thread's rest buckets after Go's log `G`** (R2d' A4): inside the window
(`|G| < |A₀|`), the replay arm at the backend's log; past it, `srvRest` at Go's log (the ghost log,
`ghostOf_past`). -/
def srvRestR (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (rp : RestartPt) (G : List EntryModel) :
    IProp GF :=
  if G.length < rp.A₀.length then srvRestRp E γr rp.A₀ (restReplay γr k0 rp G) else srvRest E γr k0 G

/-- `srvRestR` in the auth mode `on` (auth-lease S3a, Draft rev 5 §4, the `srvRestM` form): the replay
arm at `srvRestRpM`, past the window `srvRestM`. -/
def srvRestRM (E : apply.AEnv GF) (γr : ReadNames) (k0 : Nat) (rp : RestartPt) (G : List EntryModel) :
    IProp GF :=
  if G.length < rp.A₀.length then srvRestRpM E γr rp.A₀ (restReplay γr k0 rp G) else srvRestM E γr k0 G

/-- **The batch over Go's log** (R2d' A5; `kvBatch`'s window form): Go's log through the batch
and the backend's log committed, Go's start index at most `|G|` and Go's index `ai` at `G`; the
batch's `v3` (`c`, the effective consistent index) the model's (`c0`) past the window, the window's
entries at or below `c` (`bootstrap.go:255-273` restores `ci` to the backend's, at least its applied
index), the start's `c0` at most raft's first index (a fresh backend's `0`), and the backend's log's
entries normal or v1 conf changes (the shapes of the batches that applied them, `logShape`). -/
def kvBatchR (γr : ReadNames) (c ai : w64) (rp : RestartPt) (G ms : List EntryModel) : IProp GF :=
  iprop(srvRLogLb γr.raft (G ++ ms) ∗ srvRLogLb γr.raft rp.A₀ ∗
    ⌜uint.Z ai = uint.Z γr.raft.ai0 + G.length ∧ rp.b ≤ G.length ∧
      uint.Z γr.raft.ai0 + rp.A₀.length ≤ uint.Z c ∧ uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0 ∧
      (∀ m ∈ rp.A₀, m.typ = W32 0 ∨ m.typ = W32 1) ∧
      ∀ m ∈ ms, uint.Z γr.raft.ai0 + rp.A₀.length < uint.Z m.index →
        (uint.Z c < uint.Z m.index ↔ uint.Z γr.kv.c0 < uint.Z m.index)⌝)

instance kvBatchR_persistent (γr : ReadNames) (c ai : w64) (rp : RestartPt) (G ms : List EntryModel) :
    Persistent (kvBatchR (GF := GF) γr c ai rp G ms) := by
  unfold kvBatchR; infer_instance

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The replay changes only the members: its buckets are the backend log's model's. -/
theorem restReplay_bk (γr : ReadNames) {k0 : Nat} (rp : RestartPt) (G : List EntryModel) :
    (restReplay γr k0 rp G).bk = (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀)).bk := by
  unfold restReplay
  rw [fold_restEntryV2]

/-- The leases' records written over two images with the same buckets have the same buckets. -/
theorem restLeasesWith_bk_congr (f : w64 → w64) (ids : List w64) (r r' : apply.RestM)
    (h : r.bk = r'.bk) : (apply.restLeasesWith f ids r).bk = (apply.restLeasesWith f ids r').bk := by
  unfold apply.restLeasesWith
  induction ids generalizing r r' with
  | nil => exact h
  | cons id ids ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold apply.restGrantT
    rw [apply.RestM.putIn_bk, apply.RestM.putIn_bk, h]


/-- **A first start's** rest buckets are lean's. -/
theorem srvRestR_first (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (G : List EntryModel) :
    srvRestR E γr k0 RestartPt.first G = srvRest E γr k0 G := by
  unfold srvRestR; simp [RestartPt.first]

/-- Past the window, `srvRest` at Go's log. -/
theorem srvRestR_past (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (rp : RestartPt) (G : List EntryModel)
    (h : rp.A₀.length ≤ G.length) : srvRestR E γr k0 rp G = srvRest E γr k0 G := by
  unfold srvRestR; rw [if_neg (by omega)]

/-- Inside the window, the replay arm. -/
theorem srvRestR_in (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (rp : RestartPt) (G : List EntryModel)
    (h : G.length < rp.A₀.length) :
    srvRestR E γr k0 rp G = srvRestRp E γr rp.A₀ (restReplay γr k0 rp G) := by
  unfold srvRestR; rw [if_pos h]

theorem srvRestRM_first (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (G : List EntryModel) :
    srvRestRM (GF := GF) E γr k0 RestartPt.first G = srvRestM E γr k0 G := by
  unfold srvRestRM; simp [RestartPt.first]

theorem srvRestRM_past (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (rp : RestartPt)
    (G : List EntryModel) (h : rp.A₀.length ≤ G.length) : srvRestRM (GF := GF) E γr k0 rp G = srvRestM E γr k0 G := by
  unfold srvRestRM; rw [if_neg (by omega)]

theorem srvRestRM_in (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (rp : RestartPt) (G : List EntryModel)
    (h : G.length < rp.A₀.length) :
    srvRestRM (GF := GF) E γr k0 rp G = srvRestRpM E γr rp.A₀ (restReplay γr k0 rp G) := by
  unfold srvRestRM; rw [if_pos h]

/-- The replay arm at the model's image is `srvRest`. -/
theorem srvRestRp_model (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    srvRestRp E γr A (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)) = srvRest E γr k0 A := by
  unfold srvRestRp srvRest srvRestRpB srvRestB; rfl

/-- The replay arm at the model's image is `srvRestM`. -/
theorem srvRestRpM_model (E : apply.AEnv GF) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    srvRestRpM (GF := GF) E γr A (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)) =
      srvRestM E γr k0 A := by
  rfl

open Iris.ProofMode in
/-- **The replay arm as `srvRestB`'s two parts** (R2d'a A3; `srvRestB_eq_at`'s form): the rest
buckets at the backend's table and the image, and the ids ever. -/
theorem srvRestRpB_eq_at (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (r : apply.RestM) :
    srvRestRpB (GF := GF) E γr A r ⊣⊢ srvRestAt E (appliedTable γr A) r ∗ srvEver E A := by
  unfold srvRestRpB
  cases h : E.lg
  · have hat : srvRestAt (GF := GF) E (appliedTable γr A) r = E.RO r := by
      unfold srvRestAt; rw [h]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hat]
    constructor
    · iintro H; iframe H; iapply srvEver_false E A h
    · iintro ⟨H, -⟩; iexact H
  · simp only [↓reduceIte]
    exact .rfl

open Iris.ProofMode in
/-- **The replay arm's `E.RO`** (R2d'a A4): the rest resource at an image whose members are
the arm's image's, given back unchanged (what a replayed `AddNode` takes, `applyConfChange.spec`'s `v3 = false` case). -/
theorem srvRestRpB_ro (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (r : apply.RestM) :
    srvRestRpB (GF := GF) E γr A r ⊢ ∃ rs : apply.RestM, E.RO rs ∗ ⌜rs.mem = r.mem⌝ ∗
      (E.RO rs -∗ srvRestRpB E γr A r) := by
  unfold srvRestRpB
  cases h : E.lg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro H
    iexists r
    iframe H
    isplitr
    · ipureintro; rfl
    iintro H; iexact H
  · simp only [↓reduceIte]
    iintro ⟨H, HU⟩
    ihave ⟨%f, %Hf, H1, H2, H3, H4⟩ := (srvRestAt_open E _ _).1 $$ H
    iexists apply.restLeasesWith f (srvIds E (appliedTable γr A).ids) r
    iframe H1
    isplitr
    · ipureintro; exact apply.restLeasesWith_mem _ _ _
    iintro H1
    iframe HU
    iapply (srvRestAt_open E _ _).2
    iexists f
    iframe H1 H2 H3 H4
    ipureintro; exact Hf

/-- One more replayed entry (Go's log one longer, past the start index). -/
theorem restReplay_snoc (γr : ReadNames) {k0 : Nat} (rp : RestartPt) (G : List EntryModel) (m : EntryModel)
    (hb : rp.b ≤ G.length) :
    restReplay γr k0 rp (G ++ [m]) = restEntryV2 m (restReplay γr k0 rp G) := by
  unfold restReplay
  rw [List.drop_append_of_le_length hb, List.foldl_append]
  rfl

/-- A conf entry's replay is the identity (`ccRest false`). -/
theorem restEntryV2_conf (m : EntryModel) (r : apply.RestM) (h : m.typ ≠ W32 0) :
    restEntryV2 m r = r := by
  unfold restEntryV2
  rw [if_neg h]
  split <;> rfl

/-- The replay keeps the members' ids. -/
theorem restReplay_memKeys (γr : ReadNames) {k0 : Nat} (rp : RestartPt) (G : List EntryModel) (k : w64) :
    ((restReplay γr k0 rp G).mem !! k).isSome =
      ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀)).mem !! k).isSome := by
  unfold restReplay
  rw [fold_restEntryV2]
  show ((foldMem _ _).lookup k).isSome = (GMap.lookup _ k).isSome
  rw [foldMem_lookup]
  cases (GMap.lookup _ k) <;> rfl

/-- (2026-12-11) A member's attribute writes keep its id and peer URLs. -/
theorem gK_id_peer (S : List EntryModel) (k : w64) (mm : apply.MemberM) :
    (gK S k mm).id = mm.id ∧ (gK S k mm).peerURLs = mm.peerURLs := by
  induction S generalizing mm with
  | nil => exact ⟨rfl, rfl⟩
  | cons m S ih =>
    show (gK S k (attrStepK k m mm)).id = _ ∧ (gK S k (attrStepK k m mm)).peerURLs = _
    obtain ⟨h1, h2⟩ := ih (attrStepK k m mm)
    rw [h1, h2]
    unfold attrStepK
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- (2026-12-11) **The replayed members are the directory's iff the ghost log's are** (`membersDirOk`: the replay
writes attributes only, which keep ids and peer URLs). -/
theorem membersDirOk_restReplay (γr : ReadNames) {k0 : Nat} (rp : RestartPt) (G : List EntryModel) (ps : List w64)
    (dir : w64 → List GoString) :
    membersDirOk (restReplay γr k0 rp G).mem ps dir ↔
      membersDirOk (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀)).mem ps dir := by
  have he : (restReplay γr k0 rp G).mem =
      foldMem (G.drop rp.b) (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀)).mem := by
    unfold restReplay; rw [fold_restEntryV2]
  rw [he]
  have hl := fun k => foldMem_lookup (G.drop rp.b)
    (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀)).mem k
  constructor
  · intro h
    refine membersDirOk_congr _ _ ps dir h (fun k => ?_) (fun k mm' hk => ?_)
    · show (GMap.lookup _ k).isSome = (GMap.lookup _ k).isSome
      rw [hl k]; cases (GMap.lookup _ k) <;> rfl
    · refine ⟨gK (G.drop rp.b) k mm', ?_, ?_⟩
      · show (foldMem (G.drop rp.b) _).lookup k = _
        rw [hl k]
        have hk' : GMap.lookup _ k = some mm' := hk
        rw [hk']; rfl
      · obtain ⟨h1, h2⟩ := gK_id_peer (G.drop rp.b) k mm'
        exact ⟨h1.symm, h2.symm⟩
  · intro h
    refine membersDirOk_congr _ _ ps dir h (fun k => ?_) (fun k mm' hk => ?_)
    · show (GMap.lookup _ k).isSome = (GMap.lookup _ k).isSome
      rw [hl k]; cases (GMap.lookup _ k) <;> rfl
    · have hk' : (foldMem (G.drop rp.b) _).lookup k = some mm' := hk
      rw [hl k] at hk'
      cases h0 : GMap.lookup (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀)).mem k with
      | none => rw [h0] at hk'; cases hk'
      | some mm0 =>
        rw [h0] at hk'
        simp only [Option.map_some, Option.some.injEq] at hk'
        subst hk'
        obtain ⟨h1, h2⟩ := gK_id_peer (G.drop rp.b) k mm0
        exact ⟨mm0, by first | rfl | exact h0, h1, h2⟩

/-- (B6′, 2026-12-04) The replay keeps the members' peer URLs (attribute writes only,
`foldMem_peerURLs`). -/
theorem restReplay_memPeers (γr : ReadNames) {k0 : Nat} (rp : RestartPt) (G : List EntryModel) (k : w64) :
    ((restReplay γr k0 rp G).mem !! k).map apply.MemberM.peerURLs =
      ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀)).mem !! k).map
        apply.MemberM.peerURLs := by
  unfold restReplay
  rw [fold_restEntryV2]
  show ((foldMem _ _).lookup k).map _ = (GMap.lookup _ k).map _
  exact foldMem_peerURLs _ _ k

/-- (k0, ledger 2026-12-12) **A committed log's rest buckets do not depend on the start index**: inside the boot log
every entry is a conf change (`restModelAt_bk_conf`), past it the boot log's entries put back every boot member
(`restModelAt_catch`), so the buckets of `restModelAt … k0` are `restModel`'s. What the merged snapshot's image
(`mergedImgM`, the model's buckets) takes of the apply thread's rest state. -/
theorem restModelAt_bk_inv (γr : ReadNames) (k0 : Nat) (L : List EntryModel)
    (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft L ⊢
      ⌜(restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ L)).bk =
        (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ L)).bk⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv2 := Hinv
  iunfold srvRaftLogInv at Hinv2
  icases Hinv2 with ⟨-, #Hcl, -, %Hai, %Hpre, #Hb, %Hok⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hp := srvRLogLb_prefix γr.raft (γr.raft.raft.boot.map EntryModel.ofM) L $$ [Hb HA]
  · iframe Hb HA
  ipureintro
  have hai0 : uint.Z γr.raft.ai0 = 0 := by rw [Hai, Hpre]; rfl
  have hc00 : γr.kv.c0 = W64 0 := by word
  rw [Hpre, List.nil_append, hc00]
  rcases Hp with ⟨R, hR⟩ | hpb
  · rw [← hR]
    obtain ⟨-, hnd, hbo, -⟩ := Hok
    rw [restModelAt_catch γr.raft.raft.vs γr.raft.raft.boot k0 R hbo hnd Hurl (fun e he cc hd => Hbcc0 e he cc hd)]
  · obtain ⟨-, -, hbo, -⟩ := Hok
    apply restModelAt_bk_conf
    intro m hm
    have hm' : m ∈ γr.raft.raft.boot.map EntryModel.ofM := hpb.subset hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm'
    obtain ⟨k, hk⟩ := List.getElem?_of_mem he
    have hty1 := (hbo.2.2 k e hk).2.2.1
    simp only [EntryModel.ofM, hty1]; decide

/-- (k0, ledger 2026-12-12) **A committed log at least as long as the boot log has the model's rest state whatever the
start index** (`restModelAt_catch`): what the received snapshot's recovered members take (`applySnapshot`'s `hcatch`). -/
theorem restModelAt_catch_inv (γr : ReadNames) (k0 : Nat) (L : List EntryModel)
    (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0) (hbl : γr.raft.raft.boot.length ≤ L.length) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft L ⊢
      ⌜restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ L) =
        restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ L)⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv2 := Hinv
  iunfold srvRaftLogInv at Hinv2
  icases Hinv2 with ⟨-, #Hcl, -, %Hai, %Hpre, #Hb, %Hok⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hp := srvRLogLb_prefix γr.raft (γr.raft.raft.boot.map EntryModel.ofM) L $$ [Hb HA]
  · iframe Hb HA
  ipureintro
  have hai0 : uint.Z γr.raft.ai0 = 0 := by rw [Hai, Hpre]; rfl
  have hc00 : γr.kv.c0 = W64 0 := by word
  rw [Hpre, List.nil_append, hc00]
  obtain ⟨-, hnd, hbo, -⟩ := Hok
  have hR : ∃ R, γr.raft.raft.boot.map EntryModel.ofM ++ R = L := by
    rcases Hp with hR | hpb
    · exact hR
    · refine ⟨[], ?_⟩
      rw [List.append_nil]
      have h1 := hpb.length_le
      rw [List.length_map] at h1
      exact (hpb.eq_of_length (by rw [List.length_map]; omega)).symm
  obtain ⟨R, hR⟩ := hR
  rw [← hR]
  exact restModelAt_catch γr.raft.raft.vs γr.raft.raft.boot k0 R hbo hnd Hurl (fun e he cc hd => Hbcc0 e he cc hd)

/-- (invariant **I-N**; member-start lead 12, 2026-12-12) **The rest members' ids over a log of the server's changes**:
from members whose ids are `S`, normal entries and conf entries whose v1 changes are `AddNode`s of nodes of `S` keep
the ids `S` (`ccRest` only inserts a node of `S`, and removes none). -/
theorem restFold_keys (c0 : w64) (S : GSet w64) (D : List EntryModel)
    (hD : ∀ m ∈ D, m.typ ≠ W32 0 → ∀ cc, ccDecodeV1 m.data = some cc → cc.type = W32 0 ∧ cc.nodeId ∈ S) :
    ∀ r : apply.RestM, (∀ k, (r.mem !! k).isSome = true ↔ k ∈ S) →
      ∀ k, ((D.foldl (fun r m => restEntry c0 m r) r).mem !! k).isSome = true ↔ k ∈ S := by
  induction D with
  | nil => intro r h; exact h
  | cons m D ih =>
    intro r h
    rw [List.foldl_cons]
    apply ih (fun m' hm' => hD m' (List.mem_cons_of_mem _ hm'))
    intro k
    by_cases ht : m.typ = W32 0
    · rw [restEntry_normal_memKeys c0 m r ht]; exact h k
    · unfold restEntry
      rw [if_neg ht]
      cases hd : ccDecodeV1 m.data with
      | none => exact h k
      | some cc =>
        obtain ⟨hct, hin⟩ := hD m List.mem_cons_self ht cc hd
        exact ⟨fun hk => ccRest_memKeys _ cc r S hin (fun k' hk' => (h k').1 hk') k hk,
          fun hk => ccRest_memKeys_mono _ cc r hct k ((h k).2 hk)⟩

/-- (I-N; member-start lead 12) **Once the generation holds the whole boot log, the applied members' ids are the
voters**: at `k0` past the boot log (a first start), or over a log holding the boot log (`restModelAt_catch`), a log
whose conf changes are `AddNode`s of voters keeps the boot members' ids, the voters `ps`. What the raft loop's view row
(`srvCfgOkN`) takes at a first start, at a restart past the boot log and after a snapshot. -/
theorem srvMemIds_eq_cfg (ps : List w64) (boot : List EntryM) (k0 : Nat) (D : List EntryModel)
    (hb : srvBootLogOk ps boot) (hnd : ps.Nodup) (hurl : bootURLsOk boot)
    (hbcc : ∀ e ∈ boot, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc)
    (hD : ∀ m ∈ D, m.typ ≠ W32 0 → ∀ cc, ccDecodeV1 m.data = some cc →
      cc.type = W32 0 ∧ cc.nodeId ∈ (GMap.listToSet ps : GSet w64))
    (hpast : boot.length ≤ k0 ∨ ∃ R, boot.map EntryModel.ofM ++ R = D) :
    srvMemIds (W64 0) boot k0 D = GMap.listToSet ps := by
  have hr : restModelAt (W64 0) boot k0 D = restModel (W64 0) boot D := by
    rcases hpast with h | ⟨R, rfl⟩
    · exact restModelAt_full _ _ _ _ h
    · exact restModelAt_catch ps boot k0 R hb hnd hurl hbcc
  have h0 : ∀ k, ((restBoot boot).mem !! k).isSome = true ↔ k ∈ (GMap.listToSet ps : GSet w64) := by
    intro k
    constructor
    · refine memBoot_keys boot _ (fun e he cc hd => ?_) k
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 he
      obtain ⟨-, -, -, ⟨m, hdm, -, hpk⟩⟩ := hb.2.2 j e hj
      rw [hd] at hdm
      cases hdm
      rw [GMap.elem_of_list_to_set]
      exact List.mem_of_getElem? hpk
    · intro hk
      show ((memBoot boot) !! k).isSome = true
      rw [GMap.elem_of_list_to_set] at hk
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hk
      have hlt : j < boot.length := by
        rw [hb.1]; exact (List.getElem?_eq_some_iff.1 hj).1
      obtain ⟨e, he⟩ : ∃ e, boot[j]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
      obtain ⟨-, -, -, ⟨m, hdm, -, hpk⟩⟩ := hb.2.2 j e he
      rw [hj] at hpk
      cases hpk
      exact memBoot_cover _ e (List.mem_of_getElem? he) m hdm
  apply GMap.set_eq
  intro x
  rw [srvMemIds_elem, hr]
  exact restFold_keys (W64 0) _ D hD (restBoot boot) h0 x

/-- (I-N; member-start lead 12) **`srvMemIds_eq_cfg` over the server's committed log**: once the generation's boot
members `k0` or the committed log `L` reach the boot log's length, the applied members' ids after `L` are the voters
(the log's conf changes `AddNode`s of voters, `srv_committed_ccBoot`; its entries normal or v1 conf changes,
`srvRLogLb`'s `srvIdxOkW`). -/
theorem srvMemIds_cfg_inv (γ : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (E : CoPset)
    (hL : ↑srvLogN ⊆ E) (hbl : γ.raft.boot.length ≤ max k0 (γ.pre ++ L).length) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ L ⊢
      |={E}=> ⌜srvMemIds (W64 0) γ.raft.boot k0 (γ.pre ++ L) = γ.raft.cfg⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv2 := Hinv
  iunfold srvRaftLogInv at Hinv2
  icases Hinv2 with ⟨-, #Hcl, -, -, %Hpre, #Hb, %Hok⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hp := srvRLogLb_prefix γ (γ.raft.boot.map EntryModel.ofM) L $$ [Hb HA]
  · iframe Hb HA
  ihave #HA2 := HA
  iunfold srvRLogLb at HA2
  icases HA2 with ⟨#Hc, %Hidx⟩
  imod srv_committed_ccBoot γ (srvLE γ L) E hL $$ [$Hinv $Hc] with %Hall
  imodintro; ipureintro
  obtain ⟨-, hnd, hbo, -⟩ := Hok
  rw [Hpre, List.nil_append] at hbl ⊢
  refine srvMemIds_eq_cfg γ.raft.vs γ.raft.boot k0 L hbo hnd Hurl (fun e he cc hd => Hbcc0 e he cc hd) ?_ ?_
  · intro m hm ht cc hd
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
    have h1 : m.typ = W32 1 := by
      rcases (Hidx n m hn).2 with h | ⟨h, -⟩
      · exact absurd h ht
      · exact h
    have he : m.toLE ∈ srvLE γ L := by
      unfold srvLE; rw [Hpre, List.nil_append]; exact List.mem_map_of_mem hm
    have := Hall _ he (by simpa [EntryModel.toLE] using h1) cc (by simpa [EntryModel.toLE] using hd)
    exact ⟨this.1, this.2.1⟩
  · by_cases hk : γ.raft.boot.length ≤ k0
    · exact Or.inl hk
    · refine Or.inr ?_
      have hlen : γ.raft.boot.length ≤ L.length := by omega
      rcases Hp with hR | hpb
      · exact hR
      · refine ⟨[], ?_⟩
        rw [List.append_nil]
        have h1 := hpb.length_le
        rw [List.length_map] at h1
        exact (hpb.eq_of_length (by rw [List.length_map]; omega)).symm

/-- (I-N; member-start lead 15) **`epCsAt` reports the voters** past the empty log, where the boot log is covered by
the recovered boot members or the log (`srvMemIds_cfg_inv`). -/
theorem epCsAt_voters_inv (γ : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (cs : Loc) (E : CoPset)
    (hL : ↑srvLogN ⊆ E) (hne : L ≠ []) (hbl : γ.raft.boot.length ≤ max k0 (γ.pre ++ L).length) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ L ∗ epCsAt γ k0 L cs ⊢ |={E}=> epCsVoters γ cs := by
  iintro ⟨#Hinv, #HA, #Hc⟩
  imod srvMemIds_cfg_inv γ k0 L E hL hbl $$ [Hinv HA] with %Hids
  · iframe Hinv HA
  imodintro
  iapply epCsAt_voters_of γ k0 L cs hne Hids $$ Hc

/-- (I-N; member-start lead 15) **The voters' conf state is `epCsAt`** where the boot log is covered by the
recovered boot members or the log (`srvMemIds_cfg_inv`). -/
theorem epCsAt_of_voters_inv (γ : ServerRaftNames) (k0 : Nat) (L : List EntryModel) (cs : Loc) (E : CoPset)
    (hL : ↑srvLogN ⊆ E) (hbl : γ.raft.boot.length ≤ max k0 (γ.pre ++ L).length) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ L ∗ epCsVoters γ cs ⊢ |={E}=> epCsAt γ k0 L cs := by
  iintro ⟨#Hinv, #HA, #Hc⟩
  imod srvMemIds_cfg_inv γ k0 L E hL hbl $$ [Hinv HA] with %Hids
  · iframe Hinv HA
  imodintro
  iapply epCsAt_of_voters γ k0 L cs Hids $$ Hc

/-- (I-N; member-start lead 13) **At the empty log, from all the boot members, the applied members' ids are the
voters** (`srvMemIds_eq_cfg` at `D = []`, from the cluster's boot log, `srvClusterOk`): the view's membership row at
a first start. -/
theorem srvMemIds_boot_cfg (γ : ServerRaftNames) (k0 : Nat) (hk : γ.raft.boot.length ≤ k0) :
    srvRaftLogInv (GF := GF) γ ⊢ ⌜srvMemIds (W64 0) γ.raft.boot k0 [] = γ.raft.cfg⌝ := by
  iintro #Hinv
  iunfold srvRaftLogInv at Hinv
  icases Hinv with ⟨-, #Hcl, -, -, -, -, %Hok⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ipureintro
  obtain ⟨-, hnd, hbo, -⟩ := Hok
  exact srvMemIds_eq_cfg γ.raft.vs γ.raft.boot k0 [] hbo hnd Hurl (fun e he cc hd => Hbcc0 e he cc hd)
    (fun m hm => by simp at hm) (Or.inl hk)

/-- (I-N; member-start lead 13) `srvMemIds_cfg_inv` as the law `srvMemIds_cfg.law` (`InvCfgView.lean`). -/
theorem srvMemIds_cfg_law_holds : srvMemIds_cfg.law (GF := GF) :=
  fun γ k0 L E hL hbl => srvMemIds_cfg_inv γ k0 L E hL hbl

/-- (2026-12-12, restartwalk; ledger `ae1048086e`) **A normal entry comes after the boot log**: every boot entry is a
conf change (`srvBootLogOk`: `Type' = 1`), so a committed log `A ++ [m]` with `m` normal holds the whole boot log in
`A` (`srvBootPast`, at any `k0`). -/
theorem srvBootPast_normal_inv (γ : ServerRaftNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ (A ++ [m]) ⊢ ⌜srvBootPast γ k0 A⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv2 := Hinv
  iunfold srvRaftLogInv at Hinv2
  icases Hinv2 with ⟨-, -, -, -, %Hpre, #Hb, %Hok⟩
  ihave %Hp := srvRLogLb_prefix γ (γ.raft.boot.map EntryModel.ofM) (A ++ [m]) $$ [Hb HA]
  · iframe Hb HA
  ipureintro
  obtain ⟨-, -, hbo, -⟩ := Hok
  unfold srvBootPast
  rw [Hpre, List.nil_append]
  refine Nat.le_trans ?_ (Nat.le_max_right _ _)
  apply Classical.byContradiction
  intro hlt
  have hlt' : A.length < γ.raft.boot.length := by omega
  -- the boot log's entry at `|A|` is `m`
  have hm : (γ.raft.boot.map EntryModel.ofM)[A.length]? = some m := by
    have hlm : A.length < (γ.raft.boot.map EntryModel.ofM).length := by rw [List.length_map]; exact hlt'
    rcases Hp with ⟨R, hR⟩ | ⟨R, hR⟩
    · have e : (γ.raft.boot.map EntryModel.ofM)[A.length]? =
          (γ.raft.boot.map EntryModel.ofM ++ R)[A.length]? := (List.getElem?_append_left hlm).symm
      rw [e, hR, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simp
    · rw [← hR, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simp
  rw [List.getElem?_map] at hm
  cases hk : γ.raft.boot[A.length]? with
  | none => rw [hk] at hm; cases hm
  | some e =>
    rw [hk] at hm
    simp only [Option.map_some, Option.some.injEq] at hm
    have hty1 := (hbo.2.2 A.length e hk).2.2.1
    rw [← hm] at ht
    simp only [EntryModel.ofM, hty1] at ht
    exact absurd ht (by decide)

/-- (#102 item 6, 2026-12-22) **A normal entry's index is past the bootstrap log** (`srvBootPast_normal_inv`, at the
entry's index in the raft log): `appliedWit`'s last fact, at the apply thread's trigger. -/
theorem boot_lt_index_inv (γ : ServerRaftNames) (A : List EntryModel) (m : EntryModel) (ht : m.typ = W32 0)
    (hi : uint.Z m.index = uint.Z γ.ai0 + A.length + 1) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ (A ++ [m]) ⊢ ⌜γ.raft.boot.length < uint.nat m.index⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave %Hb := srvBootPast_normal_inv γ 0 A m ht $$ [Hinv HA]
  · iframe Hinv HA
  iunfold srvRaftLogInv at Hinv
  icases Hinv with ⟨-, -, -, -, %Hpre, -, -⟩
  ipureintro
  unfold srvBootPast at Hb
  rw [Hpre, List.nil_append, Nat.max_eq_right (Nat.zero_le _)] at Hb
  word

/-- (2026-12-12, restartwalk; ledger `d8152dcf9a`) **The entry that ends the boot log**: at a committed log `A ++ [m]`
holding the boot log while `A` does not (`srvBootPast`, from the first `k0` boot members), `A ++ [m]` is the boot log
and the members after it every boot member (`restModelAt_window`). -/
theorem restModelAt_cross_inv (γr : ReadNames) (k0 : Nat) (A : List EntryModel) (m : EntryModel)
    (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
      ⌜srvBootPast γr.raft k0 (A ++ [m]) → srvBootPast γr.raft k0 A ∨
        ∀ f, ((memBoot γr.raft.raft.boot) !! f).isSome = true →
          ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).mem !! f).isSome = true⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv2 := Hinv
  iunfold srvRaftLogInv at Hinv2
  icases Hinv2 with ⟨-, #Hcl, -, %Hai, %Hpre, #Hb, %Hok⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hp := srvRLogLb_prefix γr.raft (γr.raft.raft.boot.map EntryModel.ofM) (A ++ [m]) $$ [Hb HA]
  · iframe Hb HA
  ipureintro
  intro hG'
  by_cases hG : srvBootPast γr.raft k0 A
  · exact Or.inl hG
  right
  have hai0 : uint.Z γr.raft.ai0 = 0 := by rw [Hai, Hpre]; rfl
  have hc00 : γr.kv.c0 = W64 0 := by word
  unfold srvBootPast at hG hG'
  rw [Hpre, List.nil_append] at hG hG'
  rw [Hpre, List.nil_append, hc00]
  simp only [List.length_append, List.length_singleton] at hG'
  have hk0 : k0 < γr.raft.raft.boot.length := by omega
  have hlen : (A ++ [m]).length = γr.raft.raft.boot.length := by simp; omega
  have heq : A ++ [m] = (γr.raft.raft.boot.take γr.raft.raft.boot.length).map EntryModel.ofM := by
    rw [List.take_of_length_le (Nat.le_refl _)]
    rcases Hp with hp | hp
    · exact (hp.eq_of_length (by rw [List.length_map, hlen])).symm
    · exact hp.eq_of_length (by rw [List.length_map, hlen])
  obtain ⟨-, hnd, hbo, -⟩ := Hok
  rw [heq, restModelAt_window γr.raft.raft.vs γr.raft.raft.boot k0 _ hbo hnd Hurl
    (fun e he cc hd => Hbcc0 e he cc hd), Nat.max_eq_right (Nat.le_of_lt hk0),
    List.take_of_length_le (Nat.le_refl _)]
  exact fun f hf => hf

/-- (invariant **I-R**; 2026-12-12, member-start lead 10) **A replayed conf entry's node is an applied member**: an entry
`m` (decoding to `cm`, a voter's change, `ccApplyOk`) at index `|L| + 1` of the committed log below the backend's log
`A₀`'s end is a member of `restModelAt … k0` at `A₀`. If `A₀` holds the boot log, every voter is (`srvMemCover`); else
`A₀` is a prefix of the boot log, whose members are the first `max k0 |A₀|` boot members (`restModelAt_window`), and `m`
is one of those boot entries. (What Go's replay needs: `Recover`'s members, from the `members` bucket at the backend's
index, hold every conf entry's node below it, so `AddPeer` of a replayed node is of a known peer.) -/
theorem replay_cc_member_inv (γr : ReadNames) (k0 : Nat) (A₀ L : List EntryModel) (m : EntryModel)
    (cm : ConfChangeM) (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0) (hlt : L.length < A₀.length)
    (hdec : ccDecodeV1 m.data = some cm) (hin : cm.nodeId ∈ γr.raft.raft.cfg)
    (hmc : srvMemCover γr.raft γr.kv.c0 k0 A₀) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft (L ++ [m]) ∗ srvRLogLb γr.raft A₀ ⊢
      ⌜((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A₀)).mem !! cm.nodeId).isSome = true⌝ := by
  iintro ⟨#Hinv, #HL, #HA⟩
  ihave #Hinv2 := Hinv
  iunfold srvRaftLogInv at Hinv2
  icases Hinv2 with ⟨-, #Hcl, -, %Hai, %Hpre, #Hb, %Hok⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hp := srvRLogLb_prefix γr.raft (γr.raft.raft.boot.map EntryModel.ofM) A₀ $$ [Hb HA]
  · iframe Hb HA
  ihave %Hq := srvRLogLb_prefix γr.raft (L ++ [m]) A₀ $$ [HL HA]
  · iframe HL HA
  ipureintro
  by_cases hG : srvBootPast γr.raft k0 A₀
  · exact hmc hG _ hin
  have hai0 : uint.Z γr.raft.ai0 = 0 := by rw [Hai, Hpre]; rfl
  have hc00 : γr.kv.c0 = W64 0 := by word
  unfold srvBootPast at hG
  rw [Hpre, List.nil_append] at hG
  rw [Hpre, List.nil_append, hc00]
  have hA0b : A₀.length < γr.raft.raft.boot.length := by omega
  -- `A₀` is a prefix of the boot log, and `L ++ [m]` of `A₀`
  have hAp : A₀ <+: γr.raft.raft.boot.map EntryModel.ofM := by
    rcases Hp with hp | hp
    · have := hp.length_le; rw [List.length_map] at this; omega
    · exact hp
  have hLp : L ++ [m] <+: A₀ := by
    rcases Hq with hq | hq
    · exact hq
    · have h := hq.eq_of_length (by have := hq.length_le; simp only [List.length_append, List.length_singleton] at this ⊢; omega)
      rw [h]; exact List.prefix_refl _
  have hA0eq : A₀ = (γr.raft.raft.boot.take A₀.length).map EntryModel.ofM := by
    rw [List.map_take]; exact List.prefix_iff_eq_take.1 hAp
  -- `m` is the boot entry at `|L|`
  obtain ⟨R, hR⟩ := hLp.trans hAp
  have hm : (γr.raft.raft.boot.map EntryModel.ofM)[L.length]? = some m := by
    rw [← hR, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; simp
  rw [List.getElem?_map] at hm
  cases hk : γr.raft.raft.boot[L.length]? with
  | none => rw [hk] at hm; cases hm
  | some e =>
    rw [hk] at hm
    simp only [Option.map_some, Option.some.injEq] at hm
    have hde : ccDecodeV1 e.Data' = some cm := by subst hm; exact hdec
    obtain ⟨-, hnd, hbo, -⟩ := Hok
    rw [hA0eq, restModelAt_window γr.raft.raft.vs γr.raft.raft.boot k0 _ hbo hnd Hurl
      (fun e he cc hd => Hbcc0 e he cc hd)]
    have he : e ∈ γr.raft.raft.boot.take (max k0 A₀.length) := by
      have h1 : (γr.raft.raft.boot.take (max k0 A₀.length))[L.length]? = some e := by
        rw [List.getElem?_take_of_lt (by omega)]; exact hk
      exact List.mem_of_getElem? h1
    exact memBoot_cover _ e he cm hde

/-- (k0, ledger 2026-12-12, (a′)) **At a committed log the members of `restModelAt … k0` are boot members, at the boot
members' peer URLs, and the boot members are raft's configuration**: inside the boot log the members are the first
`max k0 n` boot members (`restModelAt_window`), past it the model's (`restModelAt_catch`), whose peer URLs are the boot
members' (`committed_peerURLs`). What `applyAll`'s snapshot case takes to carry the apply thread's members' directory
(at `k0`) to the image's members. -/
theorem restModelAt_bootUrls_inv (γr : ReadNames) (k0 : Nat) (L : List EntryModel)
    (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0) :
    ⊢ srvRaftLogInv (GF := GF) γr.raft -∗ srvRLogLb γr.raft L ={⊤}=∗
      ⌜membership.memUrlsOk (membership.memUrls (memBoot γr.raft.raft.boot))
          (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ L)).mem ∧
        (∀ k, ((memBoot γr.raft.raft.boot) !! k).isSome → k ∈ γr.raft.raft.cfg) ∧
        ∀ m : GMap w64 apply.MemberM, (∀ k, (m !! k).isSome → ((memBoot γr.raft.raft.boot) !! k).isSome) →
          GMap.size m ≤ 2 ^ 62⌝ := by
  iintro #Hinv #HA
  ihave #Hinv2 := Hinv
  iunfold srvRaftLogInv at Hinv2
  icases Hinv2 with ⟨-, #Hcl, -, %Hai, %Hpre, #Hb, %Hok⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hp := srvRLogLb_prefix γr.raft (γr.raft.raft.boot.map EntryModel.ofM) L $$ [Hb HA]
  · iframe Hb HA
  imod committed_peerURLs γr.raft L Hpre $$ Hinv HA with %Hpe
  imodintro
  ipureintro
  have hai0 : uint.Z γr.raft.ai0 = 0 := by rw [Hai, Hpre]; rfl
  have hc00 : γr.kv.c0 = W64 0 := by word
  obtain ⟨-, hnd, hbo, hlt⟩ := Hok
  have hbcc : ∀ e ∈ γr.raft.raft.boot, ∀ cc, ccDecodeV1 e.Data' = some cc →
      ccAddOk (GMap.listToSet γr.raft.raft.vs) cc := fun e he cc hd => Hbcc0 e he cc hd
  have hndS : ((bootSaved γr.raft.raft.boot).map (·.id)).Nodup := by
    rw [bootSaved_ids _ _ hbo]; exact hnd
  have hinvs : ∀ k, ((memBoot γr.raft.raft.boot) !! k).isSome → k ∈ γr.raft.raft.vs := by
    intro k hk
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 hk
    have hm := memBoot_some_mem γr.raft.raft.vs γr.raft.raft.boot hbcc k mm hmm
    rwa [bootSaved_ids _ _ hbo] at hm
  refine ⟨?_, ?_, ?_⟩
  · rw [Hpre, List.nil_append, hc00]
    intro k mm hk
    show ((memBoot γr.raft.raft.boot).lookup k).map apply.MemberM.peerURLs = some mm.peerURLs
    rcases Hp with ⟨R, hR⟩ | hpb
    · subst hR
      rw [restModelAt_catch γr.raft.raft.vs γr.raft.raft.boot k0 R hbo hnd Hurl hbcc] at hk
      rw [← Hpe k]
      change ((restModel (W64 0) γr.raft.raft.boot _).mem !! k).map apply.MemberM.peerURLs = _
      rw [hk]; rfl
    · have hL : L = (γr.raft.raft.boot.take L.length).map EntryModel.ofM := by
        rw [List.map_take]; exact List.prefix_iff_eq_take.1 hpb
      rw [hL, restModelAt_window γr.raft.raft.vs γr.raft.raft.boot k0 _ hbo hnd Hurl hbcc] at hk
      rw [memBoot_mono γr.raft.raft.vs γr.raft.raft.boot _ (fun e he => List.mem_of_mem_take he) hndS
        (fun e he => hbcc e (List.mem_of_mem_take he)) k mm hk]
      rfl
  · intro k hk
    show k ∈ GMap.listToSet γr.raft.raft.vs
    exact (GMap.elem_of_list_to_set _ _).2 (hinvs k hk)
  · intro m hm
    have hle : GMap.size m ≤ γr.raft.raft.vs.length := by
      rw [GMap.size_eq_dom_list_length]
      exact List.Nodup.length_le_of_subset (GMap.nodup_dom_list _)
        (fun f hf => hinvs f (hm f ((GMap.mem_dom_list _ f).1 hf)))
    omega

/-- **The window closes on the model** (R2d' A2; `restReplay_close` over the server's facts):
once Go's log reaches the backend's (`G = A₀`), the replayed image is the rest model of `A₀`. The
facts: the server's log invariant (the bootstrap log, its peers distinct, the start at index `0`),
the boot members' URLs (`srvClusterOk`), the committed conf entries the server's
(`srv_committed_ccBoot`), the start's `c0` at most raft's first index, and the backend's log's
entries normal or v1 conf changes (`apply`'s `logShape` of the batches that applied them). -/
theorem restReplay_closeI (γr : ReadNames) {k0 : Nat} (rp : RestartPt) (Em : CoPset) (hL : ↑srvLogN ⊆ Em)
    (hc0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0)
    (hty : ∀ m ∈ rp.A₀, m.typ = W32 0 ∨ m.typ = W32 1) :
    srvRaftLogInv (GF := GF) γr.raft ∗ srvRLogLb γr.raft rp.A₀ ⊢ |={Em}=>
      ⌜restReplay γr k0 rp rp.A₀ = restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ rp.A₀)⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv2 := Hinv
  iunfold srvRaftLogInv at Hinv2
  icases Hinv2 with ⟨-, #Hcl, -, %Hai, %Hpre, #Hb, %Hok⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hp := srvRLogLb_prefix γr.raft (γr.raft.raft.boot.map EntryModel.ofM) rp.A₀ $$ [Hb HA]
  · iframe Hb HA
  ihave #HA2 := HA
  iunfold srvRLogLb at HA2
  icases HA2 with ⟨#Hcl2, -⟩
  imod srv_committed_ccBoot γr.raft _ Em hL $$ [$Hinv $Hcl2] with %Hcc
  imodintro
  ipureintro
  have hai0 : uint.Z γr.raft.ai0 = 0 := by rw [Hai, Hpre]; rfl
  have hc00 : γr.kv.c0 = W64 0 := by word
  -- each entry of `A₀`'s conf changes the server's
  have hccA : ∀ m ∈ rp.A₀, m.typ ≠ W32 0 → ∀ cc, ccDecodeV1 m.data = some cc →
      ccApplyOk (GMap.listToSet γr.raft.raft.vs) cc := by
    intro m hm ht cc hd
    have h1 : m.typ = W32 1 := (hty m hm).resolve_left ht
    have hin : m.toLE ∈ srvLE γr.raft rp.A₀ := by
      unfold srvLE; rw [Hpre, List.nil_append]; exact List.mem_map_of_mem hm
    exact Hcc _ hin h1 cc hd
  unfold restReplay
  rw [Hpre, List.nil_append, hc00]
  rcases Hp with ⟨R, hR⟩ | hpb
  · -- past the bootstrap log
    rw [← hR]
    obtain ⟨hne, hnd, hbo, -⟩ := Hok
    -- (k0) once the log holds the boot log, the start index does not matter (`restModelAt_catch`)
    rw [restModelAt_catch γr.raft.raft.vs γr.raft.raft.boot k0 R hbo hnd Hurl (fun e he cc hd => Hbcc0 e he cc hd)]
    refine restReplay_close γr.raft.raft.vs γr.raft.raft.boot R rp.b hbo hnd Hurl ?_ ?_
    · -- (route B) the boot policy's, `srvClusterOk`'s boot fact
      intro e he cc hd
      exact Hbcc0 e he cc hd
    · intro m hm ht cc hd
      exact hccA m (by rw [← hR]; exact List.mem_append_right _ hm) ht cc hd
  · -- inside the bootstrap log: every entry a conf change, whose replay is the identity
    obtain ⟨-, -, hbo, -⟩ := Hok
    have hall : ∀ m ∈ rp.A₀.drop rp.b, m.typ ≠ W32 0 := by
      intro m hm
      have hm' : m ∈ γr.raft.raft.boot.map EntryModel.ofM :=
        hpb.subset (List.mem_of_mem_drop hm)
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm'
      obtain ⟨k, hk⟩ := List.getElem?_of_mem he
      have hty1 := (hbo.2.2 k e hk).2.2.1
      simp only [EntryModel.ofM, hty1]; decide
    generalize rp.A₀.drop rp.b = S at hall
    induction S with
    | nil => rfl
    | cons m S ih =>
      rw [List.foldl_cons, restEntryV2_conf m _ (hall m (List.mem_cons_self ..))]
      exact ih (fun m' hm' => hall m' (List.mem_cons_of_mem _ hm'))

/-- (route B, 2026-11-25) **No promotion validates on the rest model of a committed log**: its conf
changes are the committed log's (`srv_committed_ccBoot`), the boot ones the boot policy's
(`srvClusterOk`), so its bucket holds voters only (`ccValidOn_restModel_promote`). What
`applyConfChange.spec`'s promotion premise asks of its caller. -/
theorem srv_promote_novalid (γ : ServerRaftNames) (L : List EntryModel) (c0 : w64) (Em : CoPset)
    (hL : ↑srvLogN ⊆ Em) (Hidx : srvIdxOkW γ.ai0 L) :
    srvRaftLogInv (GF := GF) γ ∗ isCommittedLogLb γ.raft.cl (srvLE γ L) ⊢
      |={Em}=> ⌜∀ cc : ConfChangeM, cc.type = W32 0 → membership.ccIsPromote cc.context = true →
        membership.ccValidOn (restModel c0 γ.raft.boot (γ.pre ++ L)).bk cc = false⌝ := by
  iintro ⟨#Hinv, #Hl⟩
  ihave #Hinv2 := Hinv
  iunfold srvRaftLogInv at Hinv2
  icases Hinv2 with ⟨-, #Hcl, -, -, %Hpre, -, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, -, -, -, %Hbcc0⟩
  imod srv_committed_ccBoot γ (srvLE γ L) Em hL $$ [$Hinv $Hl] with %Hcc
  imodintro
  ipureintro
  intro cc hty hp
  refine ccValidOn_restModel_promote γ.raft.vs c0 γ.raft.boot (γ.pre ++ L)
    (fun e he cc hd => Hbcc0 e he cc hd) ?_ cc hty hp
  intro m hm ht cc' hd
  rw [Hpre, List.nil_append] at hm
  obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hm
  obtain ⟨-, hty'⟩ := Hidx k m (by rw [← hke]; exact List.getElem?_eq_getElem hk)
  rcases hty' with h0 | ⟨h1, -⟩
  · exact absurd h0 ht
  · exact Hcc m.toLE (by simp only [srvLE, Hpre, List.nil_append]; exact List.mem_map_of_mem hm) h1
      cc' hd

/-- **The apply thread's membership resource at a replayed `AddNode`** (R2d' A4): the fields
`applyConfChange(cc, ep, false)` reads (`server.go:2037-2083` at the pin `673da07c8`: `beHooks`,
the cluster, the transport, the member id), the node a peer unless the local member (an applied member,
`replay_cc_member_inv`, so a peer, `srvPeersCover`), and the resource back at the same log (a replay does not move
the ghost log, and `AddPeer` of a known peer keeps the peers). -/
theorem srvApRes_ccRep (s : Loc) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (cm : ConfChangeM)
    (hok : ccApplyOkM γr.raft cm)
    (hmem : ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem !! cm.nodeId).isSome = true) :
    srvApRes (GF := GF) s γr k0 A ⊢
      ∃ (bh : Loc) (ix : GoInterfaceOk) (lgh tl : Loc) (lid : w64) (cl lgc : Loc) (cid : w64)
        (prs : trIds),
        srvBeHooksAddr s ↦□ bh ∗ storage.isBackendHooks bh ix lgh ∗
        srvTransportAddr s ↦□ srvTrIface tl ∗ srvMemberIDAddr s ↦□ lid ∗
        srvClusterAddr s ↦□ cl ∗ membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc ∗
        membership.rcCidAddr cl ↦□ cid ∗
        ccMembRes γr.raft cl tl lid prs k0 A (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem ∗
        ⌜(cm.nodeId ≠ lid → cm.nodeId ∈ prs) ∧
          ∀ mem : GMap w64 apply.MemberM, (∀ k, (mem !! k).isSome =
              ((restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem !! k).isSome) →
            GMap.size (GMap.insert cm.nodeId (membership.ccMemberAt cm) mem) ≤ 2 ^ 62⌝ ∗
        (ccMembRes γr.raft cl tl lid prs k0 A (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem -∗
          srvApRes s γr k0 A) := by
  unfold srvApRes
  iintro ⟨%bh, %ix, %lgh, %tl, %lid, %cl, %lgc, %cid, %prs, #H1, #H2, #H3, #H4, #H5, #H6,
    #H7, #H8, Hmr, %Hp, #Hd⟩
  iexists bh, ix, lgh, tl, lid, cl, lgc, cid, prs
  iframe H1 H2 H3 H4 H5 H6 H7 H8 Hmr
  isplitr
  · ipureintro
    refine ⟨fun hne => Hp.1 _ hmem hne, fun mem hkeys => ?_⟩
    calc GMap.size (GMap.insert cm.nodeId (membership.ccMemberAt cm) mem)
        ≤ GMap.size γr.raft.raft.cfg := size_le_of_keys _ _ (by
          intro k hk
          by_cases hkk : cm.nodeId = k
          · subst hkk; exact hok.2.1
          · rw [GMap.lookup_insert_ne _ _ hkk, hkeys k] at hk; exact Hp.2.1 k hk)
      _ ≤ 2 ^ 62 := by have := Hp.2.2.1; omega
  iintro Hmr
  iexists bh, ix, lgh, tl, lid, cl, lgc, cid, prs
  iframe H1 H2 H3 H4 H5 H6 H7 H8 Hmr Hd
  ipureintro; exact Hp

/-- **The replay arm opened** (`srvRestB_open`'s form at an image `r`). -/
theorem srvRestRpB_open (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (r : apply.RestM) :
    srvRestRpB E γr A r ⊢ ∃ f : w64 → w64, ⌜E.lg = true → leaseTTLsGeReq (appliedTable γr A) f ∧ leaseTTLsMt E.mt (appliedTable γr A) f⌝ ∗
      E.RO (apply.restLeasesWith f (srvIds E (appliedTable γr A).ids) r) ∗
      apply.ltHalf E (srvIds E (appliedTable γr A).ids) ∗ srvGrantIf E ∗
      srvReqsIf E (appliedTable γr A) ∗ srvEver E A := by
  iintro H
  ihave ⟨H, HU⟩ := (srvRestRpB_eq_at E γr A r).1 $$ H
  ihave ⟨%f, %Hf, H1, H2, H3, H4⟩ := (srvRestAt_open E _ _).1 $$ H
  iexists f
  iframe H1 H2 H3 H4 HU
  ipureintro; exact Hf

/-- In a cluster that grants none, the image's `E.RO`. -/
theorem srvRestRpB_false (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (r : apply.RestM)
    (h : E.lg = false) : srvRestRpB E γr A r = E.RO r := by
  unfold srvRestRpB; rw [h]; rfl

/-- `srvRestB_close` at an image `r` (`srvRestRpB`). -/
theorem srvRestRpB_close (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (r : apply.RestM) :
    (∃ f : w64 → w64, ⌜E.lg = true → leaseTTLsGeReq (appliedTable γr A) f ∧ leaseTTLsMt E.mt (appliedTable γr A) f⌝ ∗
      E.RO (apply.restLeasesWith f (srvIds E (appliedTable γr A).ids) r) ∗
      apply.ltHalf E (srvIds E (appliedTable γr A).ids) ∗ srvGrantIf E ∗
      srvReqsIf E (appliedTable γr A) ∗ srvEver E A) ⊢
      srvRestRpB E γr A r := by
  iintro ⟨%f, %Hf, H1, H2, H3, H4, HU⟩
  iapply (srvRestRpB_eq_at E γr A r).2
  iframe HU
  iapply (srvRestAt_open E _ _).2
  iexists f
  iframe H1 H2 H3 H4
  ipureintro; exact Hf


open Iris.ProofMode in
/-- (auth-lease S3a, the mode's table) **The replay arm as `srvRestB`'s two parts** (R2d'a A3; `srvRestB_eq_at`'s form): the rest
buckets at the backend's table and the image, and the ids ever. -/
theorem srvRestRpMB_eq_at (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (r : apply.RestM) :
    srvRestRpMB (GF := GF) E γr A r ⊣⊢ srvRestAt E (appliedTableM γr A) r ∗ srvEver E A := by
  unfold srvRestRpMB
  cases h : E.lg
  · have hat : srvRestAt (GF := GF) E (appliedTableM γr A) r = E.RO r := by
      unfold srvRestAt; rw [h]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hat]
    constructor
    · iintro H; iframe H; iapply srvEver_false E A h
    · iintro ⟨H, -⟩; iexact H
  · simp only [↓reduceIte]
    exact .rfl

open Iris.ProofMode in
/-- (auth-lease S3a, the mode's table) **The replay arm's `E.RO`** (R2d'a A4): the rest resource at an image whose members are
the arm's image's, given back unchanged (what a replayed `AddNode` takes, `applyConfChange.spec`'s `v3 = false` case). -/
theorem srvRestRpMB_ro (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (r : apply.RestM) :
    srvRestRpMB (GF := GF) E γr A r ⊢ ∃ rs : apply.RestM, E.RO rs ∗ ⌜rs.mem = r.mem⌝ ∗
      (E.RO rs -∗ srvRestRpMB E γr A r) := by
  unfold srvRestRpMB
  cases h : E.lg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro H
    iexists r
    iframe H
    isplitr
    · ipureintro; rfl
    iintro H; iexact H
  · simp only [↓reduceIte]
    iintro ⟨H, HU⟩
    ihave ⟨%f, %Hf, H1, H2, H3, H4⟩ := (srvRestAt_open E _ _).1 $$ H
    iexists apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids) r
    iframe H1
    isplitr
    · ipureintro; exact apply.restLeasesWith_mem _ _ _
    iintro H1
    iframe HU
    iapply (srvRestAt_open E _ _).2
    iexists f
    iframe H1 H2 H3 H4
    ipureintro; exact Hf

/-- (auth-lease S3a, the mode's table) **The replay arm opened** (`srvRestB_open`'s form at an image `r`). -/
theorem srvRestRpMB_open (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (r : apply.RestM) :
    srvRestRpMB E γr A r ⊢ ∃ f : w64 → w64, ⌜E.lg = true → leaseTTLsGeReq (appliedTableM γr A) f ∧ leaseTTLsMt E.mt (appliedTableM γr A) f⌝ ∗
      E.RO (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids) r) ∗
      apply.ltHalf E (srvIds E (appliedTableM γr A).ids) ∗ srvGrantIf E ∗
      srvReqsIf E (appliedTableM γr A) ∗ srvEver E A := by
  iintro H
  ihave ⟨H, HU⟩ := (srvRestRpMB_eq_at E γr A r).1 $$ H
  ihave ⟨%f, %Hf, H1, H2, H3, H4⟩ := (srvRestAt_open E _ _).1 $$ H
  iexists f
  iframe H1 H2 H3 H4 HU
  ipureintro; exact Hf

/-- `srvRestB_close` at an image `r` (`srvRestRpB`). -/
theorem srvRestRpMB_close (E : apply.AEnv GF) (γr : ReadNames) (A : List EntryModel) (r : apply.RestM) :
    (∃ f : w64 → w64, ⌜E.lg = true → leaseTTLsGeReq (appliedTableM γr A) f ∧ leaseTTLsMt E.mt (appliedTableM γr A) f⌝ ∗
      E.RO (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids) r) ∗
      apply.ltHalf E (srvIds E (appliedTableM γr A).ids) ∗ srvGrantIf E ∗
      srvReqsIf E (appliedTableM γr A) ∗ srvEver E A) ⊢
      srvRestRpMB E γr A r := by
  iintro ⟨%f, %Hf, H1, H2, H3, H4, HU⟩
  iapply (srvRestRpMB_eq_at E γr A r).2
  iframe HU
  iapply (srvRestAt_open E _ _).2
  iexists f
  iframe H1 H2 H3 H4
  ipureintro; exact Hf

theorem ghostOf_length (rp : RestartPt) (G : List EntryModel) :
    (ghostOf rp G).length = G.length + (rp.A₀.length - G.length) := by
  simp [ghostOf]

/-- **A first start's batch** (swap batch 3, 2026-11-06): `kvBatch` at the empty backend log is
`kvBatchR` at `RestartPt.first`, given the empty log's bound and the start's `c0 ≤ ai0 ≤ c` (a
first start's `ai0 = 0`). -/
theorem kvBatchR_first (γr : ReadNames) (c ai : w64) (G ms : List EntryModel)
    (h0 : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0) (h1 : uint.Z γr.raft.ai0 ≤ uint.Z c) :
    kvBatch (GF := GF) γr c ai G ms ∗ srvRLogLb γr.raft [] ⊢ kvBatchR γr c ai RestartPt.first G ms := by
  unfold kvBatch kvBatchR
  iintro ⟨⟨#Hlb, %H⟩, #Hlb0⟩
  simp only [RestartPt.first]
  iframe Hlb Hlb0
  ipureintro
  refine ⟨H.1, Nat.zero_le _, by simpa using h1, h0, by simp, fun m hm _ => H.2 m hm⟩

end laws

end EtcdGrove
end Perennial
