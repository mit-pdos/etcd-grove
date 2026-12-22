/-
**The image's membership buckets are the rest model's** (F12 (A4), 2026-12-10; ledger "`bootClusterImageR.spec` ties no
log to the boot log", `notes/axiom-review/bootclusterimager-log-tie.md`): the pure transfer from the rest model's
buckets to a backend image's tracked membership buckets (`image_clusterImageOk`, what the restart branch gives
`Finalize`'s restart arm, in place of the retired, false hypothesis `bootClusterImageR.spec`), and the rest model's own
image at a committed log from the start (`restart_clusterImageOk`, the restart contracts' premise). `imageRestAt`'s
`bkRestAtNAL` makes the image's `members`, `members_removed` and `cluster` buckets the rest model's (the lease bucket
aside), and `Finalize`'s `MustCreateBackendBuckets` (`schema.withMemBkts`) keeps a tracked present bucket. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestLeased
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBktsFresh

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section lemmas
variable [GooseExts]

/-- A membership bucket of the image, read as `memBucketsOk` reads it (`getD ∅`), is the rest model's. -/
theorem image_memBkt {γk : KVNames} {boot : List EntryM} {i : w64} {L : List EntryModel} {D : backend.Data}
    (P : backend.BParams) (himg : imageRestAt γk boot i L D) (n : GoString)
    (hn : n = go!"cluster" ∨ n = go!"members_removed" ∨ n = go!"members") (hRB : P.RB n = true) :
    ((schema.withMemBkts (backend.rbData P D)).lookup n).getD ∅ =
      ((restModel γk.c0 boot L).bk.lookup n).getD ∅ := by
  obtain ⟨-, -, ⟨f, -, hf⟩, -⟩ := himg
  rw [schema.withMemBkts_lookup, if_pos hn, Option.getD_some]
  unfold backend.bktOf
  rw [backend.rbData_lookup, if_pos hRB]
  have hrest : n ∈ mvcc.restBuckets := by
    rcases hn with rfl | rfl | rfl <;> simp [mvcc.restBuckets]
  have hau : ¬ auth.authBkts n := by
    rcases hn with rfl | rfl | rfl <;> (unfold auth.authBkts; decide)
  have hl : mvcc.leaseName ≠ n := by
    rcases hn with rfl | rfl | rfl <;> decide
  rw [hf n hrest hau, restLeasesWith_lookup_other _ _ _ _ hl]

/-- (2026-12-22) A cluster version in the image's `cluster` bucket is in the rest model's, at any boot prefix `k` (it is
put by an applied entry, not by the boot: `clusterVerIn_restModel`). -/
theorem image_clusterVerIn {γk : KVNames} {boot : List EntryM} {i : w64} {L : List EntryModel} {D : backend.Data}
    (P : backend.BParams) (himg : imageRestAt γk boot i L D) (hRB : P.RB go!"cluster" = true) (k : Nat)
    (hv : apply.clusterVerIn (schema.withMemBkts (backend.rbData P D))) :
    apply.clusterVerIn (restModelAt γk.c0 boot k L).bk := by
  have h : apply.clusterVerIn (restModel γk.c0 boot L).bk := by
    unfold apply.clusterVerIn backend.bktOf at hv ⊢
    rw [← image_memBkt P himg _ (by simp) hRB]; exact hv
  exact (clusterVerIn_restModel _ _ L).2 ((clusterVerIn_restModel _ _ L).1 h)

/-- **The image's tracked membership buckets hold an image of members `ms`** when the rest model's own buckets do:
`imageRestAt` makes the three buckets the model's, and `withMemBkts` keeps them. (F12 (A2), 2026-12-10, coordinator-E
#84 7584761922: any members, e.g. a restart's inside the bootstrap batch, `restModelAt`'s; `image_clusterImageOk` is
its instance at the rest model's.) -/
theorem image_clusterImageOk_mem {γk : KVNames} {boot : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} (P : backend.BParams) (himg : imageRestAt γk boot i L D)
    (hRBm : P.RB go!"members" = true) (hRBr : P.RB go!"members_removed" = true)
    (hRBc : P.RB go!"cluster" = true) {ms : GMap w64 apply.MemberM}
    (hok : membership.clusterImageOk (restModel γk.c0 boot L).bk ms) :
    membership.clusterImageOk (schema.withMemBkts (backend.rbData P D)) ms := by
  unfold membership.clusterImageOk membership.memBucketsOk at hok ⊢
  rw [image_memBkt P himg _ (by simp) hRBm, image_memBkt P himg _ (by simp) hRBr,
    image_memBkt P himg _ (by simp) hRBc]
  exact hok

/-- **The image's tracked membership buckets hold an image of the rest model's members** when the rest model's own
buckets do (`image_clusterImageOk_mem` at the rest model's members). -/
theorem image_clusterImageOk {γk : KVNames} {boot : List EntryM} {i : w64} {L : List EntryModel}
    {D : backend.Data} (P : backend.BParams) (himg : imageRestAt γk boot i L D)
    (hRBm : P.RB go!"members" = true) (hRBr : P.RB go!"members_removed" = true)
    (hRBc : P.RB go!"cluster" = true)
    (hok : membership.clusterImageOk (restModel γk.c0 boot L).bk (restModel γk.c0 boot L).mem) :
    membership.clusterImageOk (schema.withMemBkts (backend.rbData P D)) (restModel γk.c0 boot L).mem :=
  image_clusterImageOk_mem P himg hRBm hRBr hRBc hok

end lemmas

section restart
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode go_etcd_io.raft.v3 in
/-- **The rest model's buckets at a committed log past the boot are an image of its members** (`restModel_clusterImageOk`
with its premises from the server's raft log invariant, as `restart_imageConf` takes the conf state's): the committed
log `A` of a fresh cluster's start (`γ.pre = []`) at least as long as the boot log is the boot log and the rest
(`srvRLogLb_prefix`), whose conf changes are the committed ones (`srv_committed_ccBoot`), the boot policy's
(`srvClusterOk`), above index `0` (`srvRLogLb_idx`); the cluster requests `Recover` accepts (`clusterVerLogOk`, the KV
invariant's: a premise). (F12 (A4'), 2026-12-10, coordinator-E #84 7579347796) At any committed log: until then only
at one at least as long as the boot log (`hboot`); a shorter one is the boot log's prefix, whose buckets are an image
of the prefix's members, the in-memory members of a restart from it (`restModelAt` at `min |A| bootLen`; at
`bootLen ≤ |A|` the rest model's, `restModelAt_full`). -/
theorem restart_clusterImageOk (γ : ServerRaftNames) (A : List EntryModel) (hpre : γ.pre = [])
    (hver : clusterVerLogOk A) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ A ⊢
      |={⊤}=> ⌜membership.clusterImageOk (restModel (W64 0) γ.raft.boot A).bk
        (restModelAt (W64 0) γ.raft.boot (min A.length γ.raft.boot.length) A).mem⌝ := by
  iintro ⟨#Hinv, #HA⟩
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv'
  icases Hinv' with ⟨-, #Hcl, -, -, -, #Hb, %Hvs0⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc0⟩
  ihave %Hpfx := srvRLogLb_prefix γ _ A $$ [Hb HA]
  · iframe Hb HA
  ihave %Hidx := srvRLogLb_idx γ A $$ HA
  ihave #HA' := HA
  iunfold srvRLogLb at HA'
  icases HA' with ⟨#Hl, -⟩
  imod srv_committed_ccBoot γ (srvLE γ A) ⊤ (fun _ _ => CoPset.mem_full) $$ [Hinv Hl] with %Hcc
  · iframe Hinv Hl
  imodintro
  ipureintro
  have hps := Hvs0.2.2.1
  have hnd := Hvs0.2.1
  have hbcc : ∀ e ∈ γ.raft.boot, ∀ cc, ccDecodeV1 e.Data' = some cc →
      ccAddOk (GMap.listToSet γ.raft.vs) cc := fun e he cc hd => Hbcc0 e he cc hd
  rcases Nat.lt_or_ge A.length γ.raft.boot.length with hboot | hboot
  · -- (F12 (A4')) inside the bootstrap batch: `A` is the boot log's first `|A|` entries
    have hk : min A.length γ.raft.boot.length = A.length := Nat.min_eq_left (by omega)
    rw [hk]
    have hA : A <+: γ.raft.boot.map EntryModel.ofM := by
      rcases Hpfx with h | h
      · have hl := h.length_le
        simp only [List.length_map] at hl
        omega
      · exact h
    have hAe : A = (γ.raft.boot.take A.length).map EntryModel.ofM := by
      have h1 := List.prefix_iff_eq_take.1 hA
      rw [List.map_take]; exact h1
    have hall := srvBootLog_all γ.raft.vs γ.raft.boot hps hbcc
    have hconf : ∀ m ∈ A, m.typ ≠ W32 0 := by
      rw [hAe]
      intro m hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      have hty := (hall e (List.mem_of_mem_take he)).1
      simp only [EntryModel.ofM, hty]; decide
    rw [← restModelAt_bk_conf (W64 0) γ.raft.boot A.length A hconf, restModelAt_eq_take]
    generalize A.length = k at hAe
    subst hAe
    have hbcc' : ∀ e ∈ γ.raft.boot.take k, ∀ cc, ccDecodeV1 e.Data' = some cc →
        ccAddOk (GMap.listToSet (γ.raft.vs.take k)) cc := by
      intro e he cc hd
      have h0 := hbcc e (List.mem_of_mem_take he) cc hd
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      obtain ⟨-, -, -, m, hm, -, hp⟩ := (srvBootLogOk_take γ.raft.vs γ.raft.boot k hps).2.2 j _
        (List.getElem?_eq_getElem hj)
      rw [hm] at hd
      cases hd
      exact ⟨h0.1, (GMap.elem_of_list_to_set _ _).2 (List.mem_of_getElem? hp), h0.2.2⟩
    have h := restModel_clusterImageOk (γ.raft.vs.take k) (γ.raft.boot.take k) []
      (srvBootLogOk_take γ.raft.vs γ.raft.boot k hps) (hnd.sublist (List.take_sublist _ _))
      (bootURLsOk_take γ.raft.boot k Hurl) hbcc' (by simp) (by simp) (by simp)
    rw [List.append_nil] at h
    exact h
  rw [Nat.min_eq_right hboot, restModelAt_full _ _ _ _ (Nat.le_refl _)]
  obtain ⟨R, hR⟩ : (γ.raft.boot.map EntryModel.ofM) <+: A := by
    rcases Hpfx with h | h
    · exact h
    · have hl := h.length_le
      simp only [List.length_map] at hl
      have : A = γ.raft.boot.map EntryModel.ofM :=
        h.eq_of_length (by simp only [List.length_map]; omega)
      rw [this]; exact List.prefix_refl _
  have hmem : ∀ m ∈ A, m.typ = W32 1 → ccWideOk γ.raft.cfg m.data := fun m hm ht =>
    Hcc m.toLE (by simp only [srvLE, hpre, List.nil_append]; exact List.mem_map_of_mem hm) ht
  have hcc : ∀ e ∈ R, e.typ ≠ W32 0 → ∀ cc, ccDecodeV1 e.data = some cc →
      ccApplyOk (GMap.listToSet γ.raft.vs) cc := by
    intro e he hne cc hd
    have hin : e ∈ A := by rw [← hR]; exact List.mem_append_right _ he
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hin
    obtain ⟨-, hty⟩ := Hidx k e (by rw [← hke]; exact List.getElem?_eq_getElem hk)
    rcases hty with h0 | ⟨h1, -⟩
    · exact absurd h0 hne
    · exact hmem e hin h1 cc hd
  have hidxA : ∀ e ∈ A, 0 < uint.Z e.index := by
    intro e he
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem he
    have := (Hidx k e (by rw [← hke]; exact List.getElem?_eq_getElem hk)).1
    word
  rw [← hR]
  exact restModel_clusterImageOk γ.raft.vs γ.raft.boot R hps hnd Hurl hbcc hcc
    (fun e he => hver e (by rw [← hR]; exact List.mem_append_right _ he))
    (fun e he => hidxA e (by rw [← hR]; exact List.mem_append_right _ he))

end restart

end EtcdGrove
end Perennial
