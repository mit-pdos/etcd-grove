/-
**The apply thread's membership resources** (D43 M5d/M5e, 2026-10-26; the user's (B): one
apply-thread resource). Lean-first (no Rocq counterpart).

`EtcdServer.applyConfChange` writes the cluster's members, raft's configuration and the
transport's peers. What it needs beyond the apply environment:
* `ccMembRes γs cl t lid rs mem`: in raft's static mode the cluster's static instance
  (`isRaftCluster`) and (D22 J-T, 2026-10-27: until then frozen, with its stop token) the live
  transport (`trLive`, the peers' ids `rs`: `AddPeer` of a known peer returns, `AddPeer_known`,
  and the snapshot path's `RemoveAllPeers` and `AddPeer`s take it), and (2026-11-01, J8a) the
  network's directory, well formed (`netDirOk`, rafthttp's `MemberNet.lean` since 2026-12-06), with the
  cluster's members `mem` (the apply thread's `clusterMem`) of it (`membersDirOk`, 2026-12-11; until then the
  persistent `srvMembersDir`), what the snapshot path's
  `AddPeer`s need of the members' URLs (`applySnapshot`'s `hdir`/`hdok`); in the dynamic mode the live
  transport, with no pool (`c.L = []`: no remote is ever started, so `RemovePeer` needs no
  no-remote token; M8's dynamic `NewServer` is to restate it), the cluster's dynamic instance and
  the removed map's writer half (`rcRemovedOwn`).
* `ccPeersAfter v3 lid m bk rs`: the peers' ids after the change: a `RemoveNode` that passes the
  validation (`ccValidOn`, or no `v3`) removes its node (`transport.RemovePeer`); (2026-12-12, ledger
  4d3ef33b1ec) a validated `AddNode` with `v3` of a node neither the local member `lid` nor a peer adds it
  (`transport.AddPeer` of a new id: the boot batch's replay at a restart inside it).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.TransportState
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.MemberNet
public import Proof.go_etcd_io.etcd.server.v3.storage.InvHooks
public import Proof.go_etcd_io.etcd.client.pkg.v3.types.URLs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MembersDir

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- `s.beHooks`. -/
abbrev srvBeHooksAddr (s : Loc) : Loc := structFieldRef EtcdServer go!"beHooks" s

/-- `s.r.transport` (the raft wrapper's `rnTransportAddr` at `s.r`). -/
abbrev srvTransportAddr (s : Loc) : Loc :=
  structFieldRef raftNodeConfig go!"transport" (structFieldRef raftNode go!"raftNodeConfig" (srvRAddr s))

/-- A `*rafthttp.Transport` as the server's `Transporter`. -/
abbrev srvTrIface (t : Loc) : GoInterface :=
  interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport.ty) #t

end addrs

section pure
variable [GooseExts]

/-- **The transport's peers after a conf change** (see the file header). -/
def ccPeersAfter (v3 : Bool) (lid : w64) (m : ConfChangeM) (bk : GMap GoString backend.BktData) (rs : trIds) :
    trIds :=
  if m.type = W32 1 ∧ (v3 = false ∨ membership.ccValidOn bk m = true) then
    rs.filter (· != m.nodeId)
  else if m.type = W32 0 ∧ v3 = true ∧ membership.ccValidOn bk m = true ∧ m.nodeId ≠ lid ∧ m.nodeId ∉ rs then
    rs ++ [m.nodeId]
  else rs

/-- (2026-12-12) Outside a `RemoveNode`, the peers after a change include the peers before. -/
theorem ccPeersAfter_sup (v3 : Bool) (lid : w64) (m : ConfChangeM) (bk : GMap GoString backend.BktData)
    (rs : trIds) (h : m.type ≠ W32 1) (f : w64) (hf : f ∈ rs) : f ∈ ccPeersAfter v3 lid m bk rs := by
  unfold ccPeersAfter
  rw [if_neg (fun h' => h h'.1)]
  split
  · exact List.mem_append_left _ hf
  · exact hf

/-- **The transport's peers cover the other boot members** (D43 M5d/M5e; 2026-10-30, the repair,
D3: static membership after boot, so for good; until then, in the dynamic mode, until the boot
entries were applied). -/
def srvPeersCover (γs : ServerRaftNames) (lid : w64) (_A : List EntryModel) (prs : trIds) : Prop :=
  ∀ f, f ∈ γs.raft.cfg → f ≠ lid → f ∈ prs

/-- **The in-memory members stay among the boot configuration's** (D43 M5e: what keeps
`AddMember`'s bound, `size ≤ 2 ^ 62`): the members of the rest model at the applied log are
members of raft's boot configuration, of at most `2 ^ 20` members (raft-entsize [r3c],
2026-11-09: the directory's bound, `NewServer`'s `Hdirps`, kept by static membership, D3; what
bounds the merged snapshot's conf state; 2026-10-31 to then fewer than `2 ^ 61`, the snapshot
track: what certifying a snapshot takes, `SnapListsOk`; until then at most `2 ^ 62`), and
(2026-11-02, the cluster-rows stage) every voter is one of them (`srvMemCover`: what makes an
attribute request of a voter's id a member's, `UpdateAttributes`' premise). -/
def srvMemOk (γs : ServerRaftNames) (c0 : w64) (k0 : Nat) (A : List EntryModel) : Prop :=
  (∀ k, ((restModelAt c0 γs.raft.boot k0 (γs.pre ++ A)).mem !! k).isSome = true → k ∈ γs.raft.cfg) ∧
    GMap.size γs.raft.cfg ≤ 2 ^ 20 ∧ srvMemCover γs c0 k0 A

/-- A normal entry keeps the members' ids. -/
theorem restEntry_normal_memKeys (c0 : w64) (m : EntryModel) (r : apply.RestM) (ht : m.typ = W32 0)
    (k : w64) : ((restEntry c0 m r).mem !! k).isSome = (r.mem !! k).isSome := by
  unfold restEntry
  rw [if_pos ht]
  split
  · rfl
  · split
    · rename_i rq _
      unfold apply.restAfter
      split
      · unfold apply.restSetVersion; split <;> rfl
      · split
        · rename_i a _
          unfold apply.restUpdateAttrs
          split
          · rfl
          · rename_i mm hl
            have hins : ((r.mem.insert a.memberID (mm.withAttrs a)) !! k).isSome = (r.mem !! k).isSome := by
              by_cases hk : a.memberID = k
              · subst hk; rw [GMap.lookup_insert, hl]; rfl
              · rw [GMap.lookup_insert_ne _ _ hk]
            split
            · exact hins
            · exact hins
        · rfl
    · rfl

theorem putIn_present (r : apply.RestM) (n' k v n : GoString) (h : (r.bk.lookup n).isSome) :
    ((r.putIn n' k v).bk.lookup n).isSome := by
  by_cases hn : n' = n
  · subst hn; simp [apply.RestM.putIn]
  · rw [putIn_other _ _ _ _ _ hn]; exact h

theorem delIn_present (r : apply.RestM) (n' k n : GoString) (h : (r.bk.lookup n).isSome) :
    ((r.delIn n' k).bk.lookup n).isSome := by
  by_cases hn : n' = n
  · subst hn; simp [apply.RestM.delIn]
  · rw [delIn_other _ _ _ _ hn]; exact h

/-- **A bucket present stays present** (every writer of the rest model puts or deletes in a
bucket, creating it if absent). -/
theorem restEntry_present (c0 : w64) (m : EntryModel) (r : apply.RestM) (n : GoString)
    (h : (r.bk.lookup n).isSome) : ((restEntry c0 m r).bk.lookup n).isSome := by
  unfold restEntry
  split
  · split
    · exact h
    · split
      · unfold apply.restAfter
        split
        · unfold apply.restSetVersion; split
          · exact putIn_present _ _ _ _ _ h
          · exact h
        · split
          · unfold apply.restUpdateAttrs
            split
            · exact h
            · split
              · exact putIn_present _ _ _ _ _ h
              · exact h
          · exact h
      · exact h
  · split
    · unfold ccRest
      split
      · split
        · exact putIn_present _ _ _ _ _ h
        · split
          · exact putIn_present _ _ _ _ _ (delIn_present _ _ _ _ h)
          · exact h
      · exact h
    · exact h

theorem restModel_present (c0 : w64) (bootLog : List EntryM) (L : List EntryModel) (n : GoString)
    (h : ((restBoot bootLog).bk.lookup n).isSome) : ((restModel c0 bootLog L).bk.lookup n).isSome := by
  unfold restModel
  generalize restBoot bootLog = r0 at h
  induction L generalizing r0 with
  | nil => exact h
  | cons m L ih => rw [List.foldl_cons]; exact ih _ (restEntry_present _ _ _ _ h)

/-! ### The rest buckets present (`restPresent`, 2026-11-02, the cluster-rows stage) -/

theorem restPresent_restBoot (bootLog : List EntryM) :
    restPresent (restBoot bootLog).bk := fun _ h => h

/-- **Every rest state of the model has them** (`restModel_present`). -/
theorem restPresent_restModel (c0 : w64) (bootLog : List EntryM) (L : List EntryModel) :
    restPresent (restModel c0 bootLog L).bk :=
  fun n hn => restModel_present c0 bootLog L n (restPresent_restBoot bootLog n hn)

theorem restPresent_putIn (r : apply.RestM) (n k v : GoString)
    (h : restPresent r.bk) : restPresent (r.putIn n k v).bk :=
  fun n' hn => putIn_present r n k v n' (h n' hn)

theorem restPresent_delIn (r : apply.RestM) (n k : GoString)
    (h : restPresent r.bk) : restPresent (r.delIn n k).bk :=
  fun n' hn => delIn_present r n k n' (h n' hn)

/-- **Buckets agreeing off `lease`, with `lease` present, keep them** (the lessor's revocation
lens, `SnapRO.lean:172-179`: it gives back `srvRestOwn` at buckets agreeing with `rs.bk` off
`mvcc.leaseName`; its hypothesis gains `lease` present, which its call sites' buckets have,
`restPresent_rbDel`). -/
theorem restPresent_congr (bk bk' : GMap GoString backend.BktData)
    (h : ∀ n, n ≠ mvcc.leaseName → bk.lookup n = bk'.lookup n)
    (hl : (bk'.lookup mvcc.leaseName).isSome = true)
    (hp : restPresent bk) : restPresent bk' := by
  intro n hn
  by_cases hnl : n = mvcc.leaseName
  · subst hnl; exact hl
  · rw [← h n hnl]; exact hp n hn

/-- **The revocation lens's form** (review round 4: the lens's hypothesis gains
`⌜(rs.bk.lookup leaseName).isSome → (bk.lookup leaseName).isSome⌝`, which both call sites,
`LessorDerive.lean:213,235`, discharge: at `rs.bk` trivially, at `rbDel` by its insert). -/
theorem restPresent_lens (bk bk' : GMap GoString backend.BktData)
    (h : ∀ n, n ≠ mvcc.leaseName → bk'.lookup n = bk.lookup n)
    (hl : (bk.lookup mvcc.leaseName).isSome = true → (bk'.lookup mvcc.leaseName).isSome = true)
    (hp : restPresent bk) : restPresent bk' :=
  restPresent_congr bk bk' (fun n hn => (h n hn).symm)
    (hl (hp _ (by simp [restBootBk, mvcc.leaseName,
      go_etcd_io.etcd.server.v3.storage.schema.leaseName]))) hp

/-- **A delete keeps them** (`rbDel` inserts its bucket): the revocation lens's call sites,
`LessorDerive.lean:213,235`, give back `rs.bk` or `rbDel rs.bk leaseName k` (round 3: the lens's
hypothesis quantifies over these, or takes `lease` present, for `restPresent_congr`). -/
theorem restPresent_rbDel (bk : GMap GoString backend.BktData) (n k : GoString)
    (h : restPresent bk) : restPresent (mvcc.rbDel bk n k) := by
  intro m hm
  by_cases hn : n = m
  · subst hn; simp [mvcc.rbDel]
  · simp only [mvcc.rbDel, GMap.lookup_insert_eq_iff, hn, false_and, false_or] at *
    first | exact h m hm | simpa [hn] using h m hm

/-- `SetVersion`'s row keeps them. -/
theorem restPresent_restSetVersion (b : Bool) (s : GoString) (r : apply.RestM)
    (h : restPresent r.bk) :
    restPresent (apply.restSetVersion b s r).bk := by
  unfold apply.restSetVersion; split
  · exact restPresent_putIn _ _ _ _ h
  · exact h

/-- `UpdateAttributes`' row keeps them. -/
theorem restPresent_restUpdateAttrs (b : Bool) (a : apply.MemberAttrModel) (r : apply.RestM)
    (h : restPresent r.bk) :
    restPresent (apply.restUpdateAttrs b a r).bk := by
  unfold apply.restUpdateAttrs; split
  · exact h
  · split
    · exact restPresent_putIn _ _ _ _ h
    · exact h

/-- `applyConfChange` keeps them. -/
theorem restPresent_ccRest (v3 : Bool) (cm : ConfChangeM) (r : apply.RestM)
    (h : restPresent r.bk) : restPresent (ccRest v3 cm r).bk := by
  unfold ccRest; split
  · split
    · exact restPresent_putIn _ _ _ _ h
    · split
      · exact restPresent_putIn _ _ _ _ (restPresent_delIn _ _ _ h)
      · exact h
  · exact h

theorem restModel_members (c0 : w64) (bootLog : List EntryM) (L : List EntryModel) :
    ((restModel c0 bootLog L).bk.lookup go!"members").isSome ∧
      ((restModel c0 bootLog L).bk.lookup go!"members_removed").isSome :=
  ⟨restModel_present _ _ _ _ (by simp [restBoot, restBootBk]),
    restModel_present _ _ _ _ (by simp [restBoot, restBootBk])⟩

/-- **The boot members' ids are the boot entries' nodes.** -/
theorem memBoot_keys (bootLog : List EntryM) (S : GSet w64)
    (h : ∀ e ∈ bootLog, ∀ cc, ccDecodeV1 e.Data' = some cc → cc.nodeId ∈ S) :
    ∀ k, ((memBoot bootLog) !! k).isSome = true → k ∈ S := by
  unfold memBoot
  suffices H : ∀ (l : List EntryM) (acc : GMap w64 apply.MemberM),
      (∀ k, (acc !! k).isSome = true → k ∈ S) →
      (∀ e ∈ l, ∀ cc, ccDecodeV1 e.Data' = some cc → cc.nodeId ∈ S) →
      ∀ k, ((l.foldl (fun mem e => match ccDecodeV1 e.Data' with
        | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
        | none => mem) acc) !! k).isSome = true → k ∈ S from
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

/-- **The boot members include every boot entry's node** (`memBoot_keys`' converse). -/
theorem memBoot_cover (bootLog : List EntryM) (e : EntryM) (he : e ∈ bootLog) (cc : ConfChangeM)
    (hd : ccDecodeV1 e.Data' = some cc) : ((memBoot bootLog) !! cc.nodeId).isSome = true := by
  unfold memBoot
  -- the fold only adds keys
  have mono : ∀ (l : List EntryM) (acc : GMap w64 apply.MemberM) (k : w64),
      (acc !! k).isSome = true →
      ((l.foldl (fun mem e => match ccDecodeV1 e.Data' with
        | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
        | none => mem) acc) !! k).isSome = true := by
    intro l
    induction l with
    | nil => intro acc k h; exact h
    | cons e l ih =>
      intro acc k h
      rw [List.foldl_cons]
      apply ih
      cases hd' : ccDecodeV1 e.Data' with
      | none => exact h
      | some cc' =>
        simp only
        by_cases hk : cc'.nodeId = k
        · subst hk; rw [GMap.lookup_insert]; rfl
        · rw [GMap.lookup_insert_ne _ _ hk]; exact h
  suffices H : ∀ (l : List EntryM) (acc : GMap w64 apply.MemberM), e ∈ l →
      ((l.foldl (fun mem e => match ccDecodeV1 e.Data' with
        | some cc => mem.insert cc.nodeId (membership.ccMemberAt cc)
        | none => mem) acc) !! cc.nodeId).isSome = true from H bootLog ∅ he
  intro l
  induction l with
  | nil => intro acc h; cases h
  | cons e' l ih =>
    intro acc h
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · apply mono
      rw [hd]; simp only; rw [GMap.lookup_insert]; rfl
    · exact ih _ h

/-- **The rest model's members at the start of a new cluster** are the boot peers (`srvBootLogOk`). -/
theorem srvMemOk_boot (γs : ServerRaftNames) (c0 : w64)
    (ps : List w64) (hpre : γs.pre = []) (hcfg : γs.raft.cfg = GMap.listToSet ps)
    (hnd : ps.Nodup) (hlen : ps.length ≤ 2 ^ 20) (hb : srvBootLogOk ps γs.raft.boot)
    {k0 : Nat} (hk0 : γs.raft.boot.length ≤ k0) :
    srvMemOk γs c0 k0 [] := by
  unfold srvMemOk srvMemCover
  simp only [restModelAt_full _ _ _ _ hk0]
  rw [hpre, List.append_nil, restModel_nil, hcfg]
  refine ⟨memBoot_keys _ _ (fun e he cc hd => ?_), ?_, ?_⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    obtain ⟨-, -, -, ⟨m, hdm, -, hpk⟩⟩ := hb.2.2 k e hk
    rw [hd] at hdm
    cases hdm
    rw [GMap.elem_of_list_to_set]
    exact List.mem_of_getElem? hpk
  · rw [GMap.size_list_to_set _ hnd]; omega
  · -- (2026-11-02, the cluster-rows stage) every boot peer a member
    intro k hk
    show ((memBoot γs.raft.boot) !! k).isSome = true
    rw [GMap.elem_of_list_to_set] at hk
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hk
    have hlt : i < γs.raft.boot.length := by
      rw [hb.1]; exact (List.getElem?_eq_some_iff.1 hi).1
    obtain ⟨e, he⟩ : ∃ e, γs.raft.boot[i]? = some e := ⟨_, List.getElem?_eq_getElem hlt⟩
    obtain ⟨-, -, -, ⟨m, hdm, -, hpk⟩⟩ := hb.2.2 i e he
    rw [hi] at hpk
    cases hpk
    exact memBoot_cover _ e (List.mem_of_getElem? he) m hdm

/-- A map whose ids are members of a set is no larger than it. -/
theorem size_le_of_keys {V : Type} (mem : GMap w64 V) (S : GSet w64)
    (h : ∀ k, (mem !! k).isSome = true → k ∈ S) : GMap.size mem ≤ GMap.size S := by
  rw [← GMap.size_dom mem]
  apply GMap.subseteq_size
  rw [GMap.elem_of_subseteq]
  intro x hx
  apply h
  rw [GMap.elem_of_dom'] at hx
  exact hx


/-- (2026-12-11) **`membersDirOk` of members with the same keys, ids and peer URLs**: what every writer of the
apply thread's members keeps (`UpdateAttributes` its name and client URLs; a re-added member, `AddMember` of a
present id, the same peer URLs; `Recover` of a committed image, B6′). -/
theorem membersDirOk_congr (mem mem' : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString)
    (h : membersDirOk mem ps dir) (hk : ∀ k, (mem' !! k).isSome = (mem !! k).isSome)
    (hv : ∀ k mm', mem' !! k = some mm' → ∃ mm, mem !! k = some mm ∧ mm'.id = mm.id ∧
      mm'.peerURLs = mm.peerURLs) :
    membersDirOk mem' ps dir := by
  obtain ⟨hs, hkeys, hval⟩ := h
  refine ⟨hs, fun k => by rw [hkeys, hk], fun k mm' hmm' => ?_⟩
  obtain ⟨mm, hmm, hid, hpu⟩ := hv k mm' hmm'
  rw [hid, hpu]
  exact hval k mm hmm

/-- (2026-12-11) The same, from the peer URLs by id and the ids of `mem'` (`memIdOk`): `Recover`'s image (B6′). -/
theorem membersDirOk_of_peers (mem mem' : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString)
    (h : membersDirOk mem ps dir)
    (hp : ∀ k, (mem' !! k).map apply.MemberM.peerURLs = (mem !! k).map apply.MemberM.peerURLs)
    (hid : ∀ k mm', mem' !! k = some mm' → mm'.id = k) :
    membersDirOk mem' ps dir := by
  refine membersDirOk_congr mem mem' ps dir h (fun k => ?_) (fun k mm' hmm' => ?_)
  · have := hp k
    cases h1 : mem' !! k <;> cases h2 : mem !! k <;> simp_all
  · have e := hp k
    rw [hmm'] at e
    cases h2 : mem !! k with
    | none => rw [h2] at e; cases e
    | some mm =>
      rw [h2] at e
      simp only [Option.map_some, Option.some.injEq] at e
      exact ⟨mm, rfl, (hid k mm' hmm').trans (h.2.2 k mm h2).1.symm, e⟩

/-- (2026-12-11) **A normal entry keeps `membersDirOk`** (`UpdateAttributes` writes a present member's name and
client URLs: `withAttrs`). -/
theorem membersDirOk_restEntry_normal (c0 : w64) (m : EntryModel) (r : apply.RestM) (ht : m.typ = W32 0)
    (ps : List w64) (dir : w64 → List GoString) (h : membersDirOk r.mem ps dir) :
    membersDirOk (restEntry c0 m r).mem ps dir := by
  refine membersDirOk_congr r.mem _ ps dir h (restEntry_normal_memKeys c0 m r ht) ?_
  intro k mm' hk
  unfold restEntry at hk
  rw [if_pos ht] at hk
  split at hk
  · exact ⟨mm', hk, rfl, rfl⟩
  · split at hk
    · rename_i rq _
      unfold apply.restAfter at hk
      split at hk
      · unfold apply.restSetVersion at hk; split at hk <;> exact ⟨mm', hk, rfl, rfl⟩
      · split at hk
        · rename_i a _
          unfold apply.restUpdateAttrs at hk
          split at hk
          · exact ⟨mm', hk, rfl, rfl⟩
          · rename_i mm hl
            have hins : ∀ (r1 : apply.RestM), r1.mem = r.mem.insert a.memberID (mm.withAttrs a) →
                r1.mem !! k = some mm' →
                ∃ mm0, r.mem !! k = some mm0 ∧ mm'.id = mm0.id ∧ mm'.peerURLs = mm0.peerURLs := by
              intro r1 e hk1
              rw [e] at hk1
              by_cases hkk : a.memberID = k
              · subst hkk; rw [GMap.lookup_insert] at hk1; cases hk1
                exact ⟨mm, hl, rfl, rfl⟩
              · rw [GMap.lookup_insert_ne _ _ hkk] at hk1; exact ⟨mm', hk1, rfl, rfl⟩
            split at hk
            · exact hins _ rfl hk
            · exact hins _ rfl hk
        · exact ⟨mm', hk, rfl, rfl⟩
    · exact ⟨mm', hk, rfl, rfl⟩

/-- (2026-12-11) **A conf change `applyConfChange` takes keeps `membersDirOk`**: an `AddNode` (`ccApplyOk`) that
validates re-adds a present member with its peer URLs (`applyConfChange.spec`'s T4 premise), under its id
(`ccMemberAt`); otherwise `ccRest` leaves the members. -/
theorem membersDirOk_ccRest (v3 : Bool) (cm : ConfChangeM) (r : apply.RestM) (ht : cm.type = W32 0)
    (hpu : v3 = true → membership.ccValidOn r.bk cm = true →
      (r.mem !! cm.nodeId).map apply.MemberM.peerURLs = some (membership.ccMemberAt cm).peerURLs)
    (ps : List w64) (dir : w64 → List GoString) (h : membersDirOk r.mem ps dir) :
    membersDirOk (ccRest v3 cm r).mem ps dir := by
  unfold ccRest
  by_cases hc : v3 = true ∧ membership.ccValidOn r.bk cm = true
  · rw [if_pos hc, if_pos ht, apply.RestM.putIn_mem]
    simp only
    have e := hpu hc.1 hc.2
    obtain ⟨mm0, hm0⟩ : ∃ mm0, r.mem !! cm.nodeId = some mm0 := by
      cases h0 : r.mem !! cm.nodeId with
      | none => rw [h0] at e; cases e
      | some mm0 => exact ⟨mm0, rfl⟩
    rw [hm0] at e
    simp only [Option.map_some, Option.some.injEq] at e
    refine membersDirOk_congr r.mem _ ps dir h (fun k => ?_) (fun k mm' hk => ?_)
    · by_cases hkk : cm.nodeId = k
      · subst hkk; rw [GMap.lookup_insert, hm0]; rfl
      · rw [GMap.lookup_insert_ne _ _ hkk]
    · by_cases hkk : cm.nodeId = k
      · subst hkk; rw [GMap.lookup_insert] at hk; cases hk
        exact ⟨mm0, hm0, (h.2.2 _ mm0 hm0).1.symm, e.symm⟩
      · rw [GMap.lookup_insert_ne _ _ hkk] at hk; exact ⟨mm', hk, rfl, rfl⟩
  · rw [if_neg hc]; exact h


/-- **The network's directory, for the apply thread's members** (invariant **I-R**, ledgers `d8152dcf9a`, 2026-12-12,
and `4d3ef33b1ec`): well formed (`netDirOk`), every voter and every member id `ps` in it, its URLs the boot members'
(`memBoot`: the directory is the deployment's, every boot peer's), and the member ids `ps` covering it. -/
def ccDirOk (γs : ServerRaftNames) (dir : w64 → List GoString) (ps : List w64) : Prop :=
  netDirOk dir ∧ (∀ f, f ∈ γs.raft.cfg → dir f ≠ []) ∧ (∀ f, f ∈ ps → dir f ≠ []) ∧
    (∀ f, dir f ≠ [] → ((memBoot γs.raft.boot) !! f).map apply.MemberM.peerURLs = some (dir f)) ∧
    (∀ f, dir f ≠ [] → f ∈ ps)

theorem ccDirOk.net {γs : ServerRaftNames} {dir : w64 → List GoString} {ps : List w64}
    (h : ccDirOk γs dir ps) : netDirOk dir := h.1

theorem ccDirOk.cfg {γs : ServerRaftNames} {dir : w64 → List GoString} {ps : List w64}
    (h : ccDirOk γs dir ps) : ∀ f, f ∈ γs.raft.cfg → dir f ≠ [] := h.2.1

theorem ccDirOk.urls {γs : ServerRaftNames} {dir : w64 → List GoString} {ps : List w64}
    (h : ccDirOk γs dir ps) :
    ∀ f, dir f ≠ [] → ((memBoot γs.raft.boot) !! f).map apply.MemberM.peerURLs = some (dir f) := h.2.2.2.1

/-- The directory's ids are the member ids `ps`. -/
theorem ccDirOk.iff {γs : ServerRaftNames} {dir : w64 → List GoString} {ps : List w64}
    (h : ccDirOk γs dir ps) : ∀ f, dir f ≠ [] ↔ f ∈ ps :=
  fun f => ⟨h.2.2.2.2 f, h.2.2.1 f⟩

/-- `ccDirOk` from members `mem` at the boot members' URLs (a start's: the boot members, or a restart's recovered
ones, `restart_peerURLs`), `ps` their ids, the directory's ids, at their URLs. -/
theorem ccDirOk_of_mem (γs : ServerRaftNames) (dir : w64 → List GoString) (ps : List w64)
    (mem : GMap w64 apply.MemberM) (hmd : membersDirOk mem ps dir) (hnet : netDirOk dir)
    (hiff : ∀ f, dir f ≠ [] ↔ f ∈ ps) (hcfg : ∀ f, f ∈ γs.raft.cfg → dir f ≠ [])
    (hu : ∀ k, (mem !! k).map apply.MemberM.peerURLs = ((memBoot γs.raft.boot) !! k).map apply.MemberM.peerURLs) :
    ccDirOk γs dir ps := by
  refine ⟨hnet, hcfg, fun f hf => (hiff f).2 hf, fun f hf => ?_, fun f hf => (hiff f).1 hf⟩
  obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.mp ((hmd.2.1 f).1 ((hiff f).1 hf))
  rw [← hu f, hmm, Option.map_some, (hmd.2.2 f mm hmm).2]

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- **The cluster and the transport, as `applyConfChange` writes them** (see the file header),
the transport `t` with the member `lid` and the peers' ids `rs`. -/
def ccMembRes (γs : ServerRaftNames) (cl t : Loc) (lid : w64) (rs : trIds)
    (mem : GMap w64 apply.MemberM) : IProp GF :=
  -- (2026-10-30, the repair, D3: static membership after boot, the old static mode's resource;
  -- until then, in the dynamic mode, the live transport with the removal registry `rcDyn`)
  -- (2026-11-01, J8a: `applySnapshot`'s `hdir`/`hdok`) also the network's directory, well formed,
  -- and the cluster's `Members()` of it, which the snapshot walk's `AddPeer`s read; (J8a-5) every
  -- voter of raft's configuration in the directory (the boot's: the configuration is its peers),
  -- so that the walk's re-added peers cover them (`srvPeersCover` after a snapshot); (2026-12-11, ledger
  -- "`bootClusterRows.spec` …") of the members `mem` the apply thread holds (`clusterMem`, in `E.RO`), the
  -- pure `membersDirOk` (until then the persistent `srvMembersDir`, false once the members change)
  iprop(membership.isRaftCluster cl ∗ ∃ (γn : NetNames GF) (c : TrN GF) (ps : List w64),
      ⌜c.lid = lid⌝ ∗ trLive γn t c rs ∗ ⌜membersDirOk mem ps γn.dir⌝ ∗ ⌜ccDirOk γs γn.dir ps⌝)

/-- **The local member a voter** (persistent; 2026-10-30, the repair, T1d: D3's static membership
needs no positional policy, the server's conf entries being the boot log's `ccPolOk`; until then,
in the dynamic mode, also D43 M5d's `srvDynPol` over the committed log): the local member `lid` is
a member of raft's configuration. -/
def srvDynLog (γs : ServerRaftNames) (lid : w64) : IProp GF :=
  iprop(⌜lid ∈ γs.raft.cfg⌝)

instance srvDynLog_persistent (γs : ServerRaftNames) (lid : w64) :
    Persistent (srvDynLog (GF := GF) γs lid) := by
  unfold srvDynLog; infer_instance

/-- **The apply thread's membership resource** (D43 M5d/M5e, the user's (B)) after the applied log
`A`: the server's fields `applyConfChange` reads (`s.beHooks` with the hooks' facts, `s.r.transport`,
`s.memberID`, `s.cluster` with its logger and id), the cluster and the transport as it writes them
(`ccMembRes`: the live transport), the peers covering the other
boot members (`srvPeersCover`), the in-memory members among the boot configuration's
(`srvMemOk`), and the dynamic mode's positional policy (`srvDynLog`). -/
def srvApRes (s : Loc) (γr : ReadNames) (k0 : Nat) (A : List EntryModel) : IProp GF :=
  iprop(∃ (bh : Loc) (ix : GoInterfaceOk) (lgh tl : Loc) (lid : w64) (cl lgc : Loc) (cid : w64)
      (prs : trIds),
    srvBeHooksAddr s ↦□ bh ∗ storage.isBackendHooks bh ix lgh ∗
    srvTransportAddr s ↦□ srvTrIface tl ∗ srvMemberIDAddr s ↦□ lid ∗
    srvClusterAddr s ↦□ cl ∗ membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc ∗
    membership.rcCidAddr cl ↦□ cid ∗
    ccMembRes γr.raft cl tl lid prs (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem ∗
    ⌜srvPeersCover γr.raft lid A prs ∧ srvMemOk γr.raft γr.kv.c0 k0 A⌝ ∗ srvDynLog γr.raft lid)

/-- (2026-11-05, R2b-3d stage 5c) **The right to stop the server `s`'s transport** (the server's
raft environment's `ST`, `srvErM`): the transport in `s`'s raft wrapper, live (`trLive`, what
`Transport.Stop_live` takes), at any names. The apply thread holds it (`srvApRes`'s `ccMembRes`)
and hands it to `raftNode.stop` at the shutdown (`srvApRes_trStop`); `NewServer` proves the
transport's `Stop` from it (`netTransport_srvTrStop`). Until then the environment's `ST` was
`False` (D43 M5e: "asked of no one", the shutdown not yet reached). -/
def srvTrStop (s : Loc) : IProp GF :=
  iprop(∃ (t : Loc) (γn : NetNames GF) (c : TrN GF) (rs : trIds),
    srvTransportAddr s ↦□ srvTrIface t ∗ trLive γn t c rs)

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}

/-- (R2b-3d stage 5c) **The transport's stop right, from the apply thread's resources** (at the
shutdown: the rest is dropped). -/
theorem srvApRes_trStop (s : Loc) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    srvApRes (GF := GF) s γr k0 A ⊢ srvTrStop s := by
  unfold srvApRes
  iintro ⟨%bh, %ix, %lgh, %tl, %lid, %cl, %lgc, %cid, %prs, -, -, #H3, -, -, -, -, -,
    Hmr, -, -⟩
  unfold ccMembRes
  icases Hmr with ⟨-, %γn, %c, %ps, -, Hl, -⟩
  unfold srvTrStop
  iexists tl, γn, c, prs
  iframe H3 Hl

/-- (2026-10-31, #11) **At most `2^20` voters** (`srvMemOk`'s bound; raft-entsize [r3c],
2026-11-09: until then fewer than `2^61`), the resource kept. -/
theorem srvApRes_cfg_size (s : Loc) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    srvApRes (GF := GF) s γr k0 A ⊢ srvApRes s γr k0 A ∗ ⌜GMap.size γr.raft.raft.cfg ≤ 2 ^ 20⌝ := by
  unfold srvApRes
  iintro ⟨%bh, %ix, %lgh, %tl, %lid, %cl, %lgc, %cid, %prs, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8,
    Hmr, %Hp, #Hd⟩
  isplitl
  · iexists bh, ix, lgh, tl, lid, cl, lgc, cid, prs
    iframe H1 H2 H3 H4 H5 H6 H7 H8 Hd
    iframe
    ipureintro; exact Hp
  ipureintro; exact Hp.2.2.1

/-- The voters members of the rest state (`srvMemOk`'s cover; `applyEntryNormal`'s premise). -/
theorem srvApRes_cover (s : Loc) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) :
    srvApRes (GF := GF) s γr k0 A ⊢ srvApRes s γr k0 A ∗ ⌜srvMemCover γr.raft γr.kv.c0 k0 A⌝ := by
  unfold srvApRes
  iintro ⟨%bh, %ix, %lgh, %tl, %lid, %cl, %lgc, %cid, %prs, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8,
    Hmr, %Hp, #Hd⟩
  isplitl
  · iexists bh, ix, lgh, tl, lid, cl, lgc, cid, prs
    iframe H1 H2 H3 H4 H5 H6 H7 H8 Hd
    iframe
    ipureintro; exact Hp
  ipureintro; exact Hp.2.2.2

/-- A normal entry keeps it (`srvApRes_normal`'s step). -/
theorem srvMemCover_normal (γs : ServerRaftNames) (c0 : w64) {k0 : Nat} (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) (h : srvMemCover γs c0 k0 A) : srvMemCover γs c0 k0 (A ++ [m]) := by
  intro k hk
  rw [← List.append_assoc, restModelAt_append, restEntry_normal_memKeys _ _ _ ht]
  exact h k hk

/-- (2026-12-11) **`ccMembRes` at other members**, whenever `membersDirOk` carries over. -/
theorem ccMembRes_mono (γs : ServerRaftNames) (cl t : Loc) (lid : w64) (rs : trIds)
    (mem mem' : GMap w64 apply.MemberM)
    (h : ∀ ps dir, membersDirOk mem ps dir → membersDirOk mem' ps dir) :
    ccMembRes (GF := GF) γs cl t lid rs mem ⊢ ccMembRes γs cl t lid rs mem' := by
  unfold ccMembRes
  iintro ⟨#Hrc, %γn, %c, %ps, %Hc, Hl, %Hd, %Hk⟩
  iframe Hrc
  iexists γn, c, ps
  iframe Hl
  ipureintro
  exact ⟨Hc, h _ _ Hd, Hk⟩

/-- (k0, 2026-12-12) **Raft's configuration's voters are members** (`ccMembRes`: each voter is in the directory,
whose ids are the members'). -/
theorem ccMembRes_cfg_mem (γs : ServerRaftNames) (cl t : Loc) (lid : w64) (rs : trIds)
    (mem : GMap w64 apply.MemberM) :
    ccMembRes (GF := GF) γs cl t lid rs mem ⊢
      ccMembRes γs cl t lid rs mem ∗ ⌜∀ f, f ∈ γs.raft.cfg → (mem !! f).isSome⌝ := by
  unfold ccMembRes
  iintro ⟨#Hrc, %γn, %c, %ps, %Hc, Hl, %Hd, %Hk⟩
  isplitl
  · iframe Hrc
    iexists γn, c, ps
    iframe Hl
    ipureintro
    exact ⟨Hc, Hd, Hk⟩
  · ipureintro
    intro f hf
    exact (Hd.2.1 f).1 ((Hk.iff f).1 (Hk.cfg f hf))

/-- **A normal entry keeps the resource** (the peers and the members as they are). -/
theorem srvApRes_normal (s : Loc) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (m : EntryModel)
    (ht : m.typ = W32 0) :
    srvApRes (GF := GF) s γr k0 A ⊢ srvApRes s γr k0 (A ++ [m]) := by
  unfold srvApRes
  iintro ⟨%bh, %ix, %lgh, %tl, %lid, %cl, %lgc, %cid, %prs, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8,
    Hmr, %Hp, #Hd⟩
  iexists bh, ix, lgh, tl, lid, cl, lgc, cid, prs
  ihave Hmr := ccMembRes_mono _ _ _ _ _ _
    (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).mem (fun ps dir hd => by
      rw [← List.append_assoc, restModelAt_append]
      exact membersDirOk_restEntry_normal _ _ _ ht ps dir hd) $$ Hmr
  iframe Hmr
  iframe #
  ipureintro
  refine ⟨Hp.1, ?_, Hp.2.2.1, srvMemCover_normal _ _ A m ht Hp.2.2.2⟩
  intro k hk
  rw [← List.append_assoc, restModelAt_append, restEntry_normal_memKeys _ _ _ ht] at hk
  exact Hp.2.1 k hk

/-- **The uber-applier, the current backend's reader pool and the apply thread's reader token,
lent** (2026-11-02, the backend-auth-split stage: for `applyConfChange`, which takes
`backend.bkRPool` and `apply.bkRT d`). (Strict M1, 2026-11-06: the reader token is the apply
thread's own of the tie's backend `d`, in `srvBeOwn`; until then mvcc's `storeRT`, in the sole
writer's `writerOwn`.) -/
theorem srvApplyKV_ua_rt_pool (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV) :
    srvApplyKV (GF := GF) s E γw γA lw x ⊢ ∃ (ua : GoInterface) (d : mvcc.KBReal),
      ⌜E.BkTie = srvBkTie d⌝ ∗
      srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E (srvApi.srvChan γA lw) ∗ apply.bkRT d ∗
      backend.bkRPool d.γB d.P d.be ∗ srvBeRO d ∗
      (srvUberApplyAddr s ↦ ua -∗ apply.bkRT d -∗ backend.bkRPool d.γB d.P d.be -∗
        srvApplyKV s E γw γA lw x) := by
  iintro H
  iunfold srvApplyKV at H
  icases H with ⟨%ua, Hua, #Hap, Hkv, Hbo, Hrest⟩
  icases srvBeOwn_pool s E $$ Hbo with ⟨%d, %Hd, #Hbro, Hpl, Hrt, Hbo⟩
  iexists ua, d
  iframe Hua Hpl Hbro Hrt
  isplitr
  · ipureintro; exact Hd
  isplitr
  · iexact Hap
  iintro Hua Hrt Hpl
  ihave Hbo := Hbo $$ Hpl Hrt
  iunfold srvApplyKV
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  isplitl [Hbo]
  · iexact Hbo
  iexact Hrest

/-- **The apply thread's backend's frozen post-lock hook** (R8, 2026-11-07, for `applyConfChange`'s
member writes, whose restated contracts take it in place of `mvcc.hookOk`): the KV resources'
`hookIs` of the tie's backend (`kvBk`), kept. -/
theorem applyKV_hookRO (E : apply.AEnv GF) (ua : GoInterface) (x : apply.ApplyKV)
    (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d) :
    apply.applyKV (GF := GF) E Ch ua x ⊢ apply.applyKV E Ch ua x ∗ backend.plHookRO d.γB E.f := by
  iintro Hkv
  iunfold apply.applyKV at Hkv
  icases Hkv with ⟨%p, %Hpe, Huo, Hko, Hcmp⟩
  iunfold apply.kvOwn at Hko
  icases Hko with ⟨Hsw, Hbk, Hll, Hrd⟩
  iunfold apply.kvBk at Hbk
  icases Hbk with ⟨%B, Hmb, Htk, #Hhk, Htie⟩
  ihave %HB : ⌜B = d⌝ $$ [Htie]
  · rw [hd]; iunfold srvBkTie at Htie; iexact Htie
  subst HB
  isplitl [Huo Hcmp Hsw Hll Hrd Hmb Htk]
  · iunfold apply.applyKV
    iexists p
    isplitr
    · ipureintro; exact Hpe
    iframe Huo Hcmp
    iunfold apply.kvOwn
    iframe Hsw Hll Hrd
    iunfold apply.kvBk
    iexists B
    iframe Hmb Htk Hhk
    rw [hd]; iunfold srvBkTie; ipureintro; rfl
  rw [← mvcc.api.etcdStorage_hookIs]
  iexact Hhk

/-- The frozen hook (`applyKV_hookRO`) at the apply thread's window. -/
theorem srvApplyKVW_hookRO (E : apply.AEnv GF) (ua : GoInterface) (x : apply.ApplyKV)
    (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d) :
    srvApplyKVW (GF := GF) E Ch ua x ⊢ srvApplyKVW E Ch ua x ∗ backend.plHookRO d.γB E.f := by
  iintro H
  iunfold srvApplyKVW at H
  icases H with ⟨%wn, %Hwn, H⟩
  ihave ⟨H, #Hh⟩ := applyKV_hookRO { E with win := wn } ua x d hd $$ H
  iframe Hh
  iunfold srvApplyKVW
  iexists wn
  iframe H
  ipureintro; exact Hwn

/-- The frozen hook (`applyKV_hookRO`), from the apply thread's applier state. -/
theorem srvApplyKV_hookRO (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV)
    (d : mvcc.KBReal) (hd : E.BkTie = srvBkTie d) :
    srvApplyKV (GF := GF) s E γw γA lw x ⊢ srvApplyKV s E γw γA lw x ∗ backend.plHookRO d.γB E.f := by
  iintro H
  iunfold srvApplyKV at H
  icases H with ⟨%ua, Hua, #Hap, Hkv, Hrest⟩
  ihave ⟨Hkv, #Hh⟩ := srvApplyKVW_hookRO E ua x d hd $$ Hkv
  iframe Hh
  iunfold srvApplyKV
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hap
  isplitl [Hkv]
  · iexact Hkv
  iexact Hrest

/-- **The uber-applier and the apply thread's reader token, lent** (for a normal entry's `Apply`,
which takes the token in `kvOwnPre` and gives it back as `apply.bkRTOf E`, `bkRTOf_srv`). -/
theorem srvApplyKV_ua_rt (s : Loc) (E : apply.AEnv GF) (γw : GName) (x : apply.ApplyKV) :
    srvApplyKV (GF := GF) s E γw γA lw x ⊢ ∃ (ua : GoInterface) (d : mvcc.KBReal),
      ⌜E.BkTie = srvBkTie d⌝ ∗
      srvUberApplyAddr s ↦ ua ∗ apply.applierFor ua E (srvApi.srvChan γA lw) ∗ apply.bkRT d ∗
      (srvUberApplyAddr s ↦ ua -∗ apply.bkRT d -∗ srvApplyKV s E γw γA lw x) := by
  iintro H
  icases srvApplyKV_ua_rt_pool s E γw x $$ H with ⟨%ua, %d, %Hd, Hua, #Hap, Hrt, Hpl, -, Hk⟩
  iexists ua, d
  iframe Hua Hap Hrt
  isplitr
  · ipureintro; exact Hd
  iintro Hua Hrt
  iapply Hk $$ Hua Hrt Hpl

/-- A conf change in the scope keeps the members among the boot configuration's. -/
theorem ccRest_memKeys (v3 : Bool) (cm : ConfChangeM) (r : apply.RestM) (S : GSet w64)
    (hin : cm.nodeId ∈ S) (h : ∀ k, (r.mem !! k).isSome = true → k ∈ S) :
    ∀ k, ((ccRest v3 cm r).mem !! k).isSome = true → k ∈ S := by
  intro k hk
  unfold ccRest at hk
  split at hk
  · split at hk
    · rw [apply.RestM.putIn_mem] at hk
      simp only at hk
      by_cases hkk : cm.nodeId = k
      · subst hkk; exact hin
      · rw [GMap.lookup_insert_ne _ _ hkk] at hk; exact h k hk
    · split at hk
      · rw [apply.RestM.putIn_mem, apply.RestM.delIn_mem] at hk
        simp only at hk
        by_cases hkk : cm.nodeId = k
        · subst hkk; rw [GMap.lookup_delete] at hk; cases hk
        · rw [GMap.lookup_delete_ne _ hkk] at hk; exact h k hk
      · exact h k hk
  · exact h k hk

/-- **A conf change of the server's policy keeps the members** (an `AddNode`: `ccRest` inserts or
leaves; no `RemoveNode`, `ccApplyOk`). -/
theorem ccRest_memKeys_mono (v3 : Bool) (cm : ConfChangeM) (r : apply.RestM) (ht : cm.type = W32 0)
    (k : w64) (h : (r.mem !! k).isSome = true) : ((ccRest v3 cm r).mem !! k).isSome = true := by
  unfold ccRest
  by_cases hc : v3 = true ∧ membership.ccValidOn r.bk cm = true
  · rw [if_pos hc, if_pos ht, apply.RestM.putIn_mem]
    simp only
    by_cases hkk : cm.nodeId = k
    · subst hkk; rw [GMap.lookup_insert]; rfl
    · rw [GMap.lookup_insert_ne _ _ hkk]; exact h
  · rw [if_neg hc]; exact h

/-- Across committed entries `B` of the server's policy (`ccLogOk`; `srvMemOk_append`'s). -/
theorem srvMemCover_append (γs : ServerRaftNames) (c0 : w64) {k0 : Nat} (A B : List EntryModel)
    (h : srvMemCover γs c0 k0 A) (hB : ccLogOk γs.raft B) : srvMemCover γs c0 k0 (A ++ B) := by
  induction B generalizing A with
  | nil => simpa using h
  | cons m B ih =>
    have h1 : srvMemCover γs c0 k0 (A ++ [m]) := by
      intro k hk
      have e : γs.pre ++ (A ++ [m]) = (γs.pre ++ A) ++ [m] := by simp
      rw [e, restModelAt_append]
      by_cases ht : m.typ = W32 0
      · rw [restEntry_normal_memKeys _ _ _ ht]; exact h k hk
      · cases hdec : ccDecodeV1 m.data with
        | none =>
          unfold restEntry
          rw [if_neg ht, hdec]
          exact h k hk
        | some cc =>
          rw [restEntry_cc _ _ cc _ ht hdec]
          exact ccRest_memKeys_mono _ cc _ (hB m (by simp) ht cc hdec).1 k (h k hk)
    have := ih (A ++ [m]) h1 (fun e he => hB e (List.mem_cons_of_mem _ he))
    simpa using this

/-- (2026-11-01, J8a-5) **`srvMemOk` across committed entries** `B` (conf changes `applyConfChange`
takes, `ccLogOk`): what the snapshot's jump to its log `A ++ B` keeps. -/
theorem srvMemOk_append (γs : ServerRaftNames) (c0 : w64) {k0 : Nat} (A B : List EntryModel)
    (h : srvMemOk γs c0 k0 A) (hB : ccLogOk γs.raft B) : srvMemOk γs c0 k0 (A ++ B) := by
  induction B generalizing A with
  | nil => simpa using h
  | cons m B ih =>
    have h1 : srvMemOk γs c0 k0 (A ++ [m]) := by
      refine ⟨?_, h.2.1, srvMemCover_append γs c0 A [m] h.2.2
        (fun e he => hB e (List.mem_cons.2 (Or.inl (List.mem_singleton.1 he))))⟩
      intro k hk
      have e : γs.pre ++ (A ++ [m]) = (γs.pre ++ A) ++ [m] := by simp
      rw [e, restModelAt_append] at hk
      by_cases ht : m.typ = W32 0
      · rw [restEntry_normal_memKeys _ _ _ ht] at hk
        exact h.1 k hk
      · cases hdec : ccDecodeV1 m.data with
        | none =>
          unfold restEntry at hk
          rw [if_neg ht, hdec] at hk
          exact h.1 k hk
        | some cc =>
          rw [restEntry_cc _ _ cc _ ht hdec] at hk
          have hin := (hB m (by simp) ht cc hdec).2.1
          exact ccRest_memKeys _ cc _ _ hin h.1 k hk
    have := ih (A ++ [m]) h1 (fun e he => hB e (List.mem_cons_of_mem _ he))
    simpa using this

/-- **The resource around a conf entry** `m` (decoding to `cm`, in the scope, the next entry after
`A`): the pieces `applyConfChange` takes, the premises it asks of them, and the way back, after
it, to the resource after `A ++ [m]`. -/
theorem srvApRes_cc (s : Loc) (γr : ReadNames) {k0 : Nat} (A : List EntryModel) (m : EntryModel) (cm : ConfChangeM)
    (γs : ServerRaftNames) (hγs : γs = γr.raft)
    (hty : m.typ ≠ W32 0) (hdec : ccDecodeV1 m.data = some cm) (hok : ccApplyOkM γr.raft cm)
    (hidx : uint.Z m.index = (γr.raft.pre ++ A).length + 1) :
    srvApRes (GF := GF) s γr k0 A ∗ srvRLogLb γr.raft (A ++ [m]) ⊢
      ∃ (bh : Loc) (ix : GoInterfaceOk) (lgh tl : Loc) (lid : w64) (cl lgc : Loc) (cid : w64)
        (prs : trIds),
        srvBeHooksAddr s ↦□ bh ∗ storage.isBackendHooks bh ix lgh ∗
        srvTransportAddr s ↦□ srvTrIface tl ∗ srvMemberIDAddr s ↦□ lid ∗
        srvClusterAddr s ↦□ cl ∗ membership.rcLgAddr cl ↦□ lgc ∗ zapLoggerOk lgc ∗
        membership.rcCidAddr cl ↦□ cid ∗
        ccMembRes γs cl tl lid prs (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem ∗
        ⌜(cm.type = W32 0 → cm.nodeId ≠ lid → cm.nodeId ∈ prs) ∧
          (cm.type = W32 1 → cm.nodeId ≠ lid) ∧
          (cm.type = W32 0 → GMap.size (GMap.insert cm.nodeId (membership.ccMemberAt cm)
            (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).mem) ≤ 2 ^ 62) ∧
          lid ∈ γr.raft.raft.cfg⌝ ∗
        (∀ v3 : Bool, ccMembRes γs cl tl lid (ccPeersAfter v3 lid cm
            (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk prs)
            (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ (A ++ [m]))).mem -∗
          srvApRes s γr k0 (A ++ [m])) := by
  subst hγs
  iintro ⟨H, -⟩
  unfold srvApRes
  icases H with ⟨%bh, %ix, %lgh, %tl, %lid, %cl, %lgc, %cid, %prs, #H1, #H2, #H3, #H4, #H5, #H6,
    #H7, #H8, Hmr, %Hp, #Hd⟩
  iunfold srvDynLog at Hd
  icases Hd with %Hl
  obtain ⟨h0, hin, -⟩ := hok
  iexists bh, ix, lgh, tl, lid, cl, lgc, cid, prs
  iframe H1 H2 H3 H4 H5 H6 H7 H8 Hmr
  isplitr
  · ipureintro
    refine ⟨fun _ hne => Hp.1 _ hin hne, fun h1 => ?_, fun _ => ?_, Hl⟩
    · rw [h0] at h1; exact absurd h1 (by simp)
    · calc GMap.size (GMap.insert cm.nodeId (membership.ccMemberAt cm) _)
          ≤ GMap.size γr.raft.raft.cfg := size_le_of_keys _ _ (by
            intro k hk
            by_cases hkk : cm.nodeId = k
            · subst hkk; exact hin
            · rw [GMap.lookup_insert_ne _ _ hkk] at hk; exact Hp.2.1 k hk)
        _ ≤ 2 ^ 62 := by have := Hp.2.2.1; omega
  iintro %v3 Hmr
  have hne1 : cm.type ≠ W32 1 := fun h1 => by rw [h0] at h1; exact absurd h1 (by simp)
  iexists bh, ix, lgh, tl, lid, cl, lgc, cid,
    ccPeersAfter v3 lid cm (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)).bk prs
  have hmem : srvMemOk γr.raft γr.kv.c0 k0 (A ++ [m]) := by
    refine ⟨?_, Hp.2.2.1, fun k hk => ?_⟩
    rotate_left
    · rw [← List.append_assoc, restModelAt_append, restEntry_cc _ _ cm _ hty hdec]
      exact ccRest_memKeys_mono _ cm _ h0 k (Hp.2.2.2 k hk)
    intro k hk
    rw [← List.append_assoc, restModelAt_append, restEntry_cc _ _ cm _ hty hdec] at hk
    exact ccRest_memKeys _ cm _ _ hin Hp.2.1 k hk
  iframe Hmr
  iframe #
  iunfold srvDynLog
  ipureintro
  exact ⟨⟨fun f hf hne => ccPeersAfter_sup _ _ _ _ _ hne1 f (Hp.1 f hf hne), hmem⟩, Hl⟩

end lemmas

end EtcdGrove
end Perennial
