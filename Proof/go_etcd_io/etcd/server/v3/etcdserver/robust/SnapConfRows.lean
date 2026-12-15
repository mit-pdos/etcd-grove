/- Lean-first (no Rocq counterpart).
**The received image's conf rows** (M6b-6 prep, 2026-12-10): inside `EtcdServer.applySnapshot`, before
`OpenSnapshotBackend`, the image `D` of the received snapshot at its index `j` carries the conf rows a crash image
needs at its stored index (`srvCrashImageAt`'s `confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m`), in
`confRowW`'s first case: every conf state a restart builds from `D`'s `members` bucket is the configuration at `j`.

All from what `applySnapshot.specSnapM`'s pre already holds, no new premise:
* the configuration at `j` is the voters' simple one (`srv_confAt_simple`, at the image's committed log `A'`,
  `srvRLogLb γr.raft A'`, of length `j`: `hiA` with the start index `0`, `srvRaftLogInv`'s);
* the `members` bucket of `D` is exactly the image's members `memI` (`himg`'s `clusterImageOk`, the bucket tracked:
  `hmemb`), voters (`hvoters`), and `memI` is the rest model's members at `A'` (`hA'`'s second conjunct), whose ids are
  the boot members' (`committed_peerURLs`, at the start's `c0 = 0`: `kvInv`'s `c0 ≤ ai0`), the voters `vs`
  (`memBoot_isSome_iff`).
`srvRaftLogInv` and `kvInv` come from `isServerM` (its atomics' KV invariants). No `boot.length ≤ j` is needed: the
in-memory members are the boot members at every committed log, and `himg` ties the bucket to them.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AppliedOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestPeers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestConf

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- **The boot members' ids are the voters** (`srvBootLogOk`: the boot log saves one member per voter). -/
private theorem memBoot_isSome_iff (ps : List w64) (boot : List EntryM) (hps : srvBootLogOk ps boot) (k : w64) :
    ((memBoot boot).lookup k).isSome = true ↔ k ∈ ps := by
  have hids := bootSaved_ids ps boot hps
  constructor
  · intro hk
    apply Classical.byContradiction
    intro hn
    rw [← hids] at hn
    have h0 : (memBoot boot).lookup k = (∅ : GMap w64 apply.MemberM).lookup k :=
      memBootFold_notin boot ∅ k hn
    rw [h0] at hk
    simp at hk
  · intro hk
    exact memBootFold_isSome boot ∅ k (by rw [hids]; exact hk)

/-- **A conf state built from an image of voter members with the voters' ids is the voters' membership**: the
`members` bucket (tracked: `hmemb`) holds exactly the members `memI` (`clusterImageOk`), all voters, whose ids are
`ps`. -/
theorem v3ConfStateIs_of_image (ps : List w64) (hnd : ps.Nodup) (P : backend.BParams) (D : backend.Data)
    (memI : GMap w64 apply.MemberM)
    (hmemb : ((backend.rbData P D).lookup go!"members").isSome)
    (himg : membership.clusterImageOk (backend.rbData P D) memI)
    (hvoters : membership.allVoters memI)
    (hkeys : ∀ k, (memI !! k).isSome = true ↔ k ∈ ps) :
    ∀ cs, v3ConfStateIs D cs → confStateIs cs (Membership.simple (GMap.listToSet ps)) := by
  have hRB : (backend.rbData P D).lookup go!"members" = D.lookup go!"members" := by
    rw [backend.rbData_lookup] at hmemb ⊢
    split
    · rfl
    · rename_i h; simp [h] at hmemb
  unfold membership.clusterImageOk membership.memBucketsOk at himg
  rw [hRB] at himg
  obtain ⟨h1, h2, -⟩ := himg
  refine confState_of_memVoters ps hnd ((D.lookup go!"members").getD ∅) ?_ ?_ D rfl
  · intro k v hkv
    obtain ⟨id, hk, hs⟩ := h2 k v hkv
    subst hk
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨hid, hl, -, -⟩ := h1 id mm hmm
    refine ⟨mm, by rw [hid], Option.some.inj (hkv.symm.trans hl), ?_, hvoters id mm hmm⟩
    rw [hid]
    exact (hkeys id).1 (by rw [hmm]; rfl)
  · intro id hid
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 ((hkeys id).2 hid)
    exact ⟨_, (h1 id mm hmm).2.1⟩

end pure

section snap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The KV's start index is at most the server's** (`kvInv`'s pure fact, under its invariant). -/
theorem kvInv_c0_le (γ : ServerRaftNames) (γk : KVNames) :
    ⊢ kvInv (GF := GF) γ γk ={⊤}=∗ ⌜uint.Z γk.c0 ≤ uint.Z γ.ai0⌝ := by
  iintro #Hinv
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  exact Hok.2.2.2.1

/-- **The received image's conf rows at the snapshot's index** (M6b-6 prep): from `applySnapshot.specSnapM`'s pre
(the server `isServerM`, the image's committed log `srvRLogLb γr.raft A'`, and the pure `hiA`, `hmemb`, `himg`,
`hA'.2`, `hvoters`), the configuration at the snapshot's index `j` and `confRowW`'s first case at it: every conf
state a restart builds from the image's `members` bucket is that configuration. -/
theorem snap_confRows (Lk : TLink GF) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (j : w64) (P : backend.BParams) (D : backend.Data)
    (A' : List EntryModel) (memI : GMap w64 apply.MemberM)
    (hiA : uint.Z j = uint.Z γr.raft.ai0 + A'.length)
    (hmemb : ((backend.rbData P D).lookup go!"members").isSome)
    (himg : membership.clusterImageOk (backend.rbData P D) memI)
    (hmem : (restModel γr.kv.c0 γr.raft.raft.boot (γr.raft.pre ++ A')).mem = memI)
    (hvoters : membership.allVoters memI)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    -- (D1, 2026-12-14) the server's CI predicate, hook predicate and batch-lock data family (`isServerM`'s)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF := srvCIP γr.raft.raft.cl)
    (HkS : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkS γ ci cl TM lw f)]
    (TMs : TMFam GF := @metaTMR _ _ _ _ _ γr.raft.raft.cl) (TMh : ApplyNames → TMFam GF := fun _ => TMs) :
    ⊢ isServerM (GF := GF) s γ ci TM E ρ γr (Lk := Lk) (PrW := PrW) (CIP := CIP) (HkS := HkS) (TMs := TMs) (TMh := TMh) -∗
      srvRLogLb γr.raft A' ={⊤}=∗
      ∃ m : Membership, confAt γr.raft.raft.cl (uint.nat j) m ∗ confRowW γr.raft.raft.cl j D m := by
  iintro #Hsrv #HA
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨-, -, -, -, #Hat, -⟩
  iunfold srvAtomicsM at Hat
  icases Hat with ⟨-, -, #Hkvi⟩
  ihave #Hkvi' : srvKVInvs E γr $$ []
  · iapply srvKVInvsM_true; iexact Hkvi
  iunfold srvKVInvs at Hkvi'
  icases Hkvi' with ⟨#HkI, -, #Hrl, -⟩
  ihave #Hrl' := Hrl
  iunfold srvRaftLogInv at Hrl'
  icases Hrl' with ⟨-, -, -, %Hai, %Hpre, -, %Hvs⟩
  imod kvInv_c0_le γr.raft γr.kv $$ HkI with %Hc0
  have hai0 : uint.Z γr.raft.ai0 = 0 := by rw [Hai, Hpre]; rfl
  have hc00 : γr.kv.c0 = W64 0 := by word
  -- the configuration at `j`: the voters' (the image's log committed, of length `j`)
  ihave #HA' := HA
  iunfold srvRLogLb at HA'
  icases HA' with ⟨#Hl, -⟩
  have hk : uint.nat j ≤ (srvLE γr.raft A').length := by
    simp only [srvLE, Hpre, List.nil_append, List.length_map]; word
  imod srv_confAt_simple γr.raft (srvLE γr.raft A') (uint.nat j) hk ⊤ (fun _ _ => CoPset.mem_full)
    (fun _ _ => CoPset.mem_full) $$ [Hrl Hl] with #Hc
  · iframe Hrl Hl
  -- the image's members' ids: the boot members' (`committed_peerURLs`), the voters
  imod committed_peerURLs γr.raft A' Hpre $$ Hrl HA with %Hpu
  rw [Hpre, List.nil_append, hc00] at hmem
  have hkeys : ∀ k, (memI !! k).isSome = true ↔ k ∈ γr.raft.raft.vs := by
    intro k
    have e := congrArg Option.isSome (Hpu k)
    simp only [Option.isSome_map] at e
    rw [← hmem]
    show ((restModel (W64 0) γr.raft.raft.boot A').mem.lookup k).isSome = true ↔ _
    rw [e]
    exact memBoot_isSome_iff _ _ Hvs.2.2.1 k
  have hcfg : γr.raft.raft.cfg = GMap.listToSet γr.raft.raft.vs := rfl
  imodintro
  iexists Membership.simple γr.raft.raft.cfg
  isplitr
  · iexact Hc
  iunfold confRowW
  ileft
  ipureintro
  rw [hcfg]
  exact v3ConfStateIs_of_image _ Hvs.2.1 P D memI hmemb himg hvoters hkeys

end snap

end EtcdGrove
end Perennial
