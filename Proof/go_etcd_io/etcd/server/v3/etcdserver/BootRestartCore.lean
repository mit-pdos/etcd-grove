/-
(bootstrap restart S5, 2026-12-03, tenth session; #34's restart plan, `notes/bootstrap-restart-s5.md`) **The pieces of
`bootstrap`'s `haveWAL` branch that are not program steps**: the static membership's pure facts for R1's law
(`membership.idsSorted` of the rest model's members at the boot ids, their directory URLs), the read entries' facts
inside the reopened WAL (`walReopened_ents`, for `bootstrapRaft`'s sized entries), the backend rows' pure part
(`bootBackendRowsRAt_pure`), and the end of the branch (`bootRestart.okR`: B1's and R1's laws, then
`bootOkR_of_parts`). Lean-first; defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterImageRest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WalReopenLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApRes
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootClusterRowsR

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The boot members' ids are among the boot entries' nodes, for a predicate (`memBoot_keys` without `GSet`). -/
theorem memBoot_keys_pred (bootLog : List EntryM) (p : w64 → Prop)
    (h : ∀ e ∈ bootLog, ∀ cc, ccDecodeV1 e.Data' = some cc → p cc.nodeId) :
    ∀ k, ((memBoot bootLog).lookup k).isSome = true → p k := by
  unfold memBoot
  suffices H : ∀ (l : List EntryM) (acc : GMap w64 apply.MemberM),
      (∀ k, (acc.lookup k).isSome = true → p k) →
      (∀ e ∈ l, ∀ cc, ccDecodeV1 e.Data' = some cc → p cc.nodeId) →
      ∀ k, ((l.foldl (fun mem e => match ccDecodeV1 e.Data' with
        | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
        | none => mem) acc).lookup k).isSome = true → p k from
    H bootLog ∅ (fun k hk => by simp at hk) h
  intro l
  induction l with
  | nil => intro acc hacc _ k hk; exact hacc k hk
  | cons e l ih =>
    intro acc hacc hl k hk
    rw [List.foldl_cons] at hk
    refine ih _ ?_ (fun e' he' => hl e' (List.mem_cons_of_mem _ he')) k hk
    intro k' hk'
    cases hd : ccDecodeV1 e.Data' with
    | none => rw [hd] at hk'; exact hacc k' hk'
    | some cc =>
      rw [hd] at hk'
      by_cases hkk : cc.nodeId = k'
      · subst hkk; exact hl e (List.mem_cons_self) cc hd
      · rw [GMap.lookup_insert_ne _ _ hkk] at hk'; exact hacc k' hk'

/-- **The boot members are exactly the boot ids** (`srvBootLogOk`: the `k`-th boot entry adds `ps[k]`). -/
theorem memBoot_isSome_iff (ps : List w64) (bootLog : List EntryM) (h : srvBootLogOk ps bootLog) (k : w64) :
    ((memBoot bootLog).lookup k).isSome = true ↔ k ∈ ps := by
  obtain ⟨hlen, -, he⟩ := h
  constructor
  · apply memBoot_keys_pred bootLog (· ∈ ps)
    intro e hmem cc hd
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    obtain ⟨-, -, -, m, hm, -, hp⟩ := he j bootLog[j] (List.getElem?_eq_getElem hj)
    rw [hm] at hd
    cases hd
    exact List.mem_of_getElem? hp
  · intro hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    have hjb : j < bootLog.length := by omega
    obtain ⟨-, -, -, m, hm, -, hp⟩ := he j bootLog[j] (List.getElem?_eq_getElem hjb)
    rw [List.getElem?_eq_getElem hj] at hp
    rw [Option.some.inj hp]
    exact memBoot_cover bootLog bootLog[j] (List.getElem_mem hjb) m hm

/-- **The static cluster's members, sorted at the boot ids** (R1's law's first premise): with the rest model's members
the boot log's (the contract's static membership), the boot ids `ps` (`srvBootLogOk`) strictly increasing. -/
theorem restMem_idsSorted (bootLog : List EntryM) (L : List EntryModel) (ps : List w64)
    (hst : ∀ f, ((restModel (W64 0) bootLog L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot bootLog).lookup f).map apply.MemberM.peerURLs)
    (hlog : srvBootLogOk ps bootLog) (hnd : ps.Nodup)
    (hlt : ps.Pairwise (fun a b => uint.Z a < uint.Z b)) :
    membership.idsSorted (restModel (W64 0) bootLog L).mem ps := by
  refine ⟨hnd, fun k => ?_, hlt.imp (fun h => by simp only [uint.Z] at h; omega)⟩
  rw [← memBoot_isSome_iff ps bootLog hlog k]
  have := congrArg Option.isSome (hst k)
  simp only [Option.isSome_map] at this
  rw [this]

/-- **The static cluster's members have the directory's URLs** (R1's law's second premise). -/
theorem restMem_dir (bootLog : List EntryM) (L : List EntryModel) (ps : List w64) (dir : w64 → List GoString)
    (hst : ∀ f, ((restModel (W64 0) bootLog L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot bootLog).lookup f).map apply.MemberM.peerURLs)
    (hdir : ∀ f ∈ ps, ((memBoot bootLog).lookup f).map apply.MemberM.peerURLs = some (dir f)) :
    ∀ f ∈ ps, ((restModel (W64 0) bootLog L).mem.lookup f).map apply.MemberM.peerURLs = some (dir f) :=
  fun f hf => (hst f).trans (hdir f hf)

/-- (lease 7(b), 2026-12-09) **The recovered cluster's members' peer URLs are the directory's**
(`srvClusterDir`'s pure part at a restart): the members are the boot ids' (`idsSorted`), each at the directory's
URLs (`restMem_dir`). -/
theorem memUrls_dir_of_sorted (mem : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString)
    (hsort : membership.idsSorted mem ps)
    (hdir : ∀ f ∈ ps, (mem.lookup f).map apply.MemberM.peerURLs = some (dir f)) :
    ∀ k us, membership.memUrls mem k = some us → us = dir k := by
  intro k us h
  unfold membership.memUrls at h
  have hs : (mem !! k).isSome := by
    cases hm : mem !! k with
    | none => rw [hm] at h; cases h
    | some _ => rfl
  have hk : k ∈ ps := (hsort.2.1 k).2 hs
  have h2 := hdir k hk
  have h3 : some us = some (dir k) := h.symm.trans h2
  exact Option.some.inj h3

end pure

section prefixLemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (F12 (A3), 2026-12-10) **The first `k` boot entries' members are the boot log's at the first `k` boot ids**
(the ids distinct: each id's only boot entry is among the first `k`). -/
theorem memBoot_take_lookup (ps : List w64) (b : List EntryM) (k : Nat) (hps : srvBootLogOk ps b)
    (hnd : ps.Nodup) (f : w64) (hf : f ∈ ps.take k) :
    (memBoot (b.take k)).lookup f = (memBoot b).lookup f := by
  have hndS : ((bootSaved b).map (·.id)).Nodup := by rw [bootSaved_ids ps b hps]; exact hnd
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
  have hlen := hps.1
  rw [List.length_take] at hj
  have hjk : j < k := by omega
  have hjb : j < b.length := by omega
  obtain ⟨-, -, -, m, hm, -, hp⟩ := hps.2.2 j b[j] (List.getElem?_eq_getElem hjb)
  have hfe : (ps.take k)[j]'(by rw [List.length_take]; omega) = m.nodeId := by
    rw [List.getElem_take]
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hp)
  have hmem : b[j] ∈ b.take k := by
    rw [List.mem_iff_getElem]
    exact ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  rw [hfe, memBoot_lookup b hndS b[j] (List.getElem_mem hjb) m hm,
    memBoot_lookup (b.take k) (bootSaved_take_nodup b k hndS) b[j] hmem m hm]

/-- (F12 (A3)) **`restMem_idsSorted` at the applied boot prefix** (`restModelAt … k`, the first `k` boot ids). -/
theorem restMemAt_idsSorted (bootLog : List EntryM) (L : List EntryModel) (ps : List w64) (k : Nat)
    (hst : ∀ f, ((restModelAt (W64 0) bootLog k L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot (bootLog.take k)).lookup f).map apply.MemberM.peerURLs)
    (hlog : srvBootLogOk ps bootLog) (hnd : ps.Nodup)
    (hlt : ps.Pairwise (fun a b => uint.Z a < uint.Z b)) :
    membership.idsSorted (restModelAt (W64 0) bootLog k L).mem (ps.take k) :=
  restMem_idsSorted (bootLog.take k) L (ps.take k) hst (srvBootLogOk_take ps bootLog k hlog)
    (hnd.sublist (List.take_sublist _ _)) (hlt.sublist (List.take_sublist _ _))

/-- (F12 (A3)) **`restMem_dir` at the applied boot prefix.** -/
theorem restMemAt_dir (bootLog : List EntryM) (L : List EntryModel) (ps : List w64) (k : Nat)
    (dir : w64 → List GoString)
    (hst : ∀ f, ((restModelAt (W64 0) bootLog k L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot (bootLog.take k)).lookup f).map apply.MemberM.peerURLs)
    (hlog : srvBootLogOk ps bootLog) (hnd : ps.Nodup)
    (hdir : ∀ f ∈ ps, ((memBoot bootLog).lookup f).map apply.MemberM.peerURLs = some (dir f)) :
    ∀ f ∈ ps.take k, ((restModelAt (W64 0) bootLog k L).mem.lookup f).map apply.MemberM.peerURLs =
      some (dir f) := by
  intro f hf
  rw [hst f, memBoot_take_lookup ps bootLog k hlog hnd f hf]
  exact hdir f (List.mem_of_mem_take hf)

/-- (rowsR, 2026-12-12) Inserting a member at its own id keeps every member under its own id. -/
theorem memIdsOk_insert {mem : GMap w64 apply.MemberM} (h : membership.memIdsOk mem) (k : w64)
    (m : apply.MemberM) (hk : m.id = k) : membership.memIdsOk (mem.insert k m) := by
  intro k' m' h'
  rcases (GMap.lookup_insert_Some mem k k' m m').1 h' with ⟨rfl, rfl⟩ | ⟨-, h'⟩
  · exact hk
  · exact h k' m' h'

/-- (rowsR) Deleting a member keeps every member under its own id. -/
theorem memIdsOk_delete {mem : GMap w64 apply.MemberM} (h : membership.memIdsOk mem) (k : w64) :
    membership.memIdsOk (mem.delete k) := by
  intro k' m' h'
  exact h k' m' ((GMap.lookup_delete_Some mem k k' m').1 h').2

/-- (rowsR) **The boot members are each under their own id** (`memBoot` inserts `ccMemberAt cc`, whose id is
`cc.nodeId`, at `cc.nodeId`). -/
theorem memBoot_memIdsOk (bootLog : List EntryM) : membership.memIdsOk (memBoot bootLog) := by
  unfold memBoot
  suffices H : ∀ (l : List EntryM) (acc : GMap w64 apply.MemberM), membership.memIdsOk acc →
      membership.memIdsOk (l.foldl (fun mem e => match ccDecodeV1 e.Data' with
        | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
        | none => mem) acc) from
    H bootLog ∅ (fun k m h => by simp at h)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons e t ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    split
    · exact memIdsOk_insert h _ _ rfl
    · exact h

/-- (rowsR) **One committed entry keeps the members each under their own id** (`ccRest`'s insert at the change's
node of `ccMemberAt`, its delete; `restUpdateAttrs`' reinsert of the found member with new attributes, same id;
the bucket writes and `restSetVersion` leave the members). -/
theorem restEntry_memIdsOk (c0 : w64) (m : EntryModel) (r : apply.RestM)
    (h : membership.memIdsOk r.mem) : membership.memIdsOk (restEntry c0 m r).mem := by
  unfold restEntry
  split
  · split
    · exact h
    · split
      · rename_i rq _
        unfold apply.restAfter
        split
        · unfold apply.restSetVersion
          split
          · exact h
          · exact h
        · split
          · rename_i a _
            unfold apply.restUpdateAttrs
            split
            · exact h
            · rename_i mm hmm
              have hid : mm.id = a.memberID := h _ _ hmm
              split
              · exact memIdsOk_insert h _ _ hid
              · exact memIdsOk_insert h _ _ hid
          · rw [apply.restAlarmOf_mem]; exact h
      · exact h
  · split
    · rename_i cc _
      unfold ccRest
      split
      · split
        · exact memIdsOk_insert h _ _ rfl
        · split
          · exact memIdsOk_delete h _
          · exact h
      · exact h
    · exact h

/-- (rowsR, 2026-12-12; ledger "rowsR: …") **The rest model's members are each under their own id** (I-M;
`bootClusterRowsR.spec`'s `memIdsOk` premise at its callers' `mem`). -/
theorem restModelAt_memIdsOk (c0 : w64) (bootLog : List EntryM) (k : Nat) (L : List EntryModel) :
    membership.memIdsOk (restModelAt c0 bootLog k L).mem := by
  unfold restModelAt
  suffices H : ∀ (l : List EntryModel) (r : apply.RestM), membership.memIdsOk r.mem →
      membership.memIdsOk (l.foldl (fun r m => restEntry c0 m r) r).mem from
    H L _ (memBoot_memIdsOk _)
  intro l
  induction l with
  | nil => intro r h; exact h
  | cons e t ih => intro r h; exact ih _ (restEntry_memIdsOk c0 e r h)

/-- (F12 (A7), 2026-12-10) **`Finalize`'s restart premise B9 (F-1's E1′ form) at the applied boot prefix**, with the
restart's URL map the boot members' (`memUrls (memBoot bootLog)`): the recovered members' URLs are theirs (the first `k`
boot members are boot members), the local member a boot member (whether or not among the first `k`: the window), and
at most `2^62` members. -/
theorem restMemAt_finalizeOk (ps : List w64) (bootLog : List EntryM) (L : List EntryModel) (id : w64) (k : Nat)
    (hst : ∀ f, ((restModelAt (W64 0) bootLog k L).mem.lookup f).map apply.MemberM.peerURLs =
      ((memBoot (bootLog.take k)).lookup f).map apply.MemberM.peerURLs)
    (hps : srvBootLogOk ps bootLog) (hnd : ps.Nodup) (hid : id ∈ ps) :
    membership.memUrlsOk (membership.memUrls (memBoot bootLog)) (restModelAt (W64 0) bootLog k L).mem ∧
      membership.memUrls (memBoot bootLog) id ≠ none ∧
      GMap.size (restModelAt (W64 0) bootLog k L).mem ≤ 2 ^ 62 := by
  have hpsk := srvBootLogOk_take ps bootLog k hps
  have hkey : ∀ f, ((restModelAt (W64 0) bootLog k L).mem.lookup f).isSome =
      ((memBoot (bootLog.take k)).lookup f).isSome := by
    intro f
    have := congrArg Option.isSome (hst f)
    simpa only [Option.isSome_map] using this
  refine ⟨?_, ?_, ?_⟩
  · intro f mm hf
    change ((restModelAt (W64 0) bootLog k L).mem.lookup f) = some mm at hf
    have hs : ((memBoot (bootLog.take k)).lookup f).isSome = true := by rw [← hkey, hf]; rfl
    have hfk : f ∈ ps.take k := (memBoot_isSome_iff (ps.take k) (bootLog.take k) hpsk f).1 hs
    have h1 := hst f
    rw [hf, memBoot_take_lookup ps bootLog k hps hnd f hfk] at h1
    unfold membership.memUrls
    exact h1.symm
  · unfold membership.memUrls
    have hs := (memBoot_isSome_iff ps bootLog hps id).2 hid
    intro h
    change ((memBoot bootLog).lookup id).map apply.MemberM.peerURLs = none at h
    rw [Option.map_eq_none_iff] at h
    rw [h] at hs
    cases hs
  · have hle : GMap.size (restModelAt (W64 0) bootLog k L).mem ≤ (ps.take k).length := by
      rw [GMap.size_eq_dom_list_length]
      exact List.Nodup.length_le_of_subset (GMap.nodup_dom_list _)
        (fun f hf => (memBoot_isSome_iff (ps.take k) (bootLog.take k) hpsk f).1
          (by rw [← hkey]; exact (GMap.mem_dom_list _ f).1 hf))
    have hl : (ps.take k).length ≤ ps.length := List.length_take_le' k ps
    obtain ⟨hlen, hlt, -⟩ := hps
    have : (ps.length : Int) < 2 ^ 61 := by rw [← hlen]; exact hlt
    omega

/-- (F12 (A7)) **The boot members' URL map is the directory's** (`srvClusterDir`'s pure part at the restart's `U`). -/
theorem memBootUrls_dir (ps : List w64) (bootLog : List EntryM) (dir : w64 → List GoString)
    (hps : srvBootLogOk ps bootLog)
    (hdir : ∀ f ∈ ps, ((memBoot bootLog).lookup f).map apply.MemberM.peerURLs = some (dir f)) :
    ∀ k us, membership.memUrls (memBoot bootLog) k = some us → us = dir k := by
  intro k us h
  unfold membership.memUrls at h
  have hs : ((memBoot bootLog).lookup k).isSome = true := by
    cases hm : (memBoot bootLog).lookup k with
    | none => change ((memBoot bootLog).lookup k).map _ = _ at h; rw [hm] at h; cases h
    | some _ => rfl
  have hk := (memBoot_isSome_iff ps bootLog hps k).1 hs
  have h2 := hdir k hk
  exact Option.some.inj (h.symm.trans h2)

end prefixLemmas


section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The reopened WAL's read entries come from sized `Save`s** (kept): the files' facts' `walEntsSized` and the read's
`walReadAllOk`, what `entsPtsZ_of_walEntsIn` takes. -/
theorem walReopened_ents [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions] (a : WalA GF)
    (inj : go.BasicIntoValInj) (id cid : w64) (w : Loc) (σ : StorContents) (Hs : WalHist) (s : w64 × w64)
    (σr : StorContents) :
    walReopened a inj id cid w σ Hs s σr ⊢
      walReopened a inj id cid w σ Hs s σr ∗
      ⌜∃ (H : List (WalOpG WalEnt)) (cut : Nat), walEntsSized H ∧ WalEnc.walReadAllOk (H.map WalOpG.toM) cut s σr⌝ := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; letI := inj
  unfold walReopened
  iintro ⟨%i, %d, %d', Ho, Hp, Hd, Hn, Hsy, Hl, Ha, Hc, %hf, Ht⟩
  isplitl
  · iexists i, d, d'
    iframe Ho Hp Hd Hn Hsy Hl Ha Hc Ht
    ipureintro; exact hf
  · ipureintro
    exact ⟨d.H, d.cut, hf.1.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.1⟩

/-- **The backend rows' pure part** (kept): the backend value and the three membership buckets tracked. -/
theorem bootBackendRowsRAt_pure (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bk : bootstrappedBackend)
    (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cl : Cluster) (t : w64) (Lk : TLink GF := TLink.triv) (rd : Bool := false) :
    bootBackendRowsRAt (GF := GF) cfg bk γA cil d cl t Lk rd ⊢
      bootBackendRowsRAt cfg bk γA cil d cl t Lk rd ∗
      ⌜bk.be' = interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be ∧
        d.P.has mvcc.membersBI ∧ d.P.has mvcc.membersRemovedBI ∧ d.P.has mvcc.clusterBI⌝ := by
  iintro H
  iunfold bootBackendRowsRAt at H
  iNamed H
  isplitl
  · iunfold bootBackendRowsRAt
    iframe Hthr Happ Hown Hrt HmetaB Hlate Hpath HisCI HbtEnd Hcons Hbh HbootM HbootRT0 HmetaSnap HhkAt Hbfile
    ipureintro; exact ⟨Hci, HγB, Hbe⟩
  · ipureintro
    exact ⟨Hbe.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.2.1, Hbe.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end defs

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **The end of the restart branch** (`bootOkR_of_parts` with B1's and R1's laws): the reopened WAL and the area's
share to `wal.restartOk` (`wal.Reopen.specSrv.law`), the recovered cluster's `Members()` rows from its members
(`bootClusterRowsR.spec`, at the sorted ids `ps` with the directory's URLs), then the parts into `bootOkR`. -/
theorem bootRestart.okR [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [inj : go.BasicIntoValInj]
    (hReo : wal.Reopen.specSrv.law (GF := GF) (hG := hG))
    (hRows : bootClusterRowsR.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (N : Nat) (dir : w64 → List GoString) (σ : StorContents) (Hs : WalHist) (i : w64) (L : List EntryModel)
    (D : backend.Data) (M : GMap Loc MemStorNamesRec) (b : Loc) (bs : bootstrappedServer)
    (sto : bootstrappedStorage) (bk : bootstrappedBackend) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
    (bv : bootstrappedRaft) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (cid : w64) (cs : ConfStateM)
    (ps : List w64) (a : WalA GF) (s : w64 × w64) (σr : StorContents) (qp : Qp)
    (hadir : a.dir = cfg.DedicatedWALDir') (hσ : walReadFacts σ)
    (hia : WalFs.InArea a.r a.dir go!"wal") (hca : cleanAbsPath a.r)
    (hM : M.lookup bv.storage' = none)
    (hps : ps ≠ [] ∧ ps.Nodup ∧ W64 0 ∉ ps ∧ id ∈ ps ∧ γ.vs = ps ∧ srvBootLogOk ps γ.boot)
    -- (F12 (A3), 2026-12-10) at the applied boot prefix (`k = min i bootLen`)
    (hsort : membership.idsSorted (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem
      (ps.take (min (uint.nat i) γ.boot.length)))
    (hdir : ∀ f ∈ ps.take (min (uint.nat i) γ.boot.length),
      ((restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem.lookup f).map apply.MemberM.peerURLs =
        some (dir f))
    {U : w64 → Option (List GoString)} (hU : ∀ k us, U k = some us → us = dir k)
    -- (k0, ledger 2026-12-12, (a′)) the restart's URL map the boot members' (`bootOkR`'s `HclBe` at it)
    (hUb : U = membership.memUrls (memBoot γ.boot))
    (hid : bc.nodeID' = id) (hrm : bc.remotes' = slice.nil) (hcs : v3ConfStateIs D cs)
    (hD : bootBackendDataR γA D) (hi : γA.m0.1 = i) (Lk : TLink GF := TLink.triv)
    (Ir : backend.BNames → IProp GF := fun _ => iprop(True)) (rd : Bool := false) :
    (b ↦ bs : IProp GF) ∗ bs.storage' ↦ sto ∗ sto.backend' ↦ bk ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗
      bs.raft' ↦ bv ∗
      transport.peerRtOk bs.prt' ∗
      walReopened a inj id cid bw.w' σ Hs s σr ∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(Fs.osPathS a.R a.r (DFrac.own qp) a.jr ∗ WalFs.walAreaRes a.jr)) ∗
      snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
      bootRaftBuiltR cfg id σ cs bv ∗ memStorRegAuth M ∗
      -- (F12 (A7), 2026-12-10) at a restart URL map `U` of the directory's URLs (the boot members' in the window)
      bootClusterDoneR bc.cl' d.be cid (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).mem U
        (restModelAt (W64 0) γ.boot (min (uint.nat i) γ.boot.length) L).bk ∗
      bootBackendRowsRAt cfg bk γA cil d γ.cl σ.hs.Term' Lk rd ∗
      bootNewPool d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB))) (bootLeft N) d.be D ∗
      -- (claim tie step 4) the apply thread's half of the backend's claim ghost (`bootOkR`'s `Hck`)
      dghostVar γA.ph.ck (DFrac.own (1 : Qp).half)
        (claimOfP d.P D) ∗
      -- (AR-10 graceful rows, 2026-12-03) the data and member directories, which the core keeps
      srvRestartDirs cfg.DataDir' ⊢
    |={⊤}=> bootOkR cfg γ id N dir σ Hs i L D M b (Lk := Lk) (Ir := Ir) (rd := rd) := by
  iintro ⟨Hb, Hsto, Hbk, Hbw, Hbc, Hbv, #Hprt, Hreo, Harea, #Hss, Hr, Hrauth, Hcl, Hbe, Hnew, Hck, Hdirs⟩
  ihave Hwal := hReo cfg a id cid bw.w' σ σr Hs s qp hadir hσ hia hca $$ [Hreo Harea]
  · iframe Hreo Harea
  imod Hwal
  iunfold bootClusterDoneR at Hcl
  iNamed Hcl
  icases Hmem with ⟨Hmem, Hvt⟩
  ihave ⟨Hmem, #Hmembers⟩ := hRows bc.cl' cid _ _ dir hsort (restModelAt_memIdsOk _ _ _ _) hdir $$ [Hmem]
  · iframe Hmem; iframe #
  icombine Hmem Hvt as Hmem
  -- (lease 7(b), 2026-12-09) the members' peer URLs the directory's
  ihave #Hrcd : srvClusterDir (GF := GF) bc.cl' dir $$ []
  · iunfold srvClusterDir
    iexists _
    iframe Hrcu
    ipureintro
    exact hU
  ihave Hok := bootOkR_of_parts cfg γ id N dir σ Hs i L D M b bs sto bk bw bc bv γA cil d cid cs ps hUb hM hps hid
    hrm hcs hD hi Lk Ir rd $$ [Hb Hsto Hbk Hbw Hbc Hbv Hwal Hr Hrauth Hvcn HclBe Hmem Hbe Hnew Hck Hdirs]
  · iframe Hb Hsto Hbk Hbw Hbc Hbv Hwal Hr Hrauth Hbe Hnew Hck Hdirs; iframe #
    iunfold bootClusterDoneR
    iframe Hvcn HclBe Hmem Hcl Hrc Hrcu Hcid Hclg
    ipureintro; exact Hclnn
  imod Hok
  imodintro
  iexact Hok

end boot

end EtcdGrove
end Perennial
