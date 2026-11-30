/-
**The raftpb instance's marshaller and unmarshaller** (W4c U4 of `notes/wal-fsext-w4c-plan.md`, "W4c U4
log"): `walRaftMr : WalMarshal` (the bytes the WAL's records hold: protobuf-go's encodings of the
canonical contents, `RaftModel/Codec.lean`, `RaftModel/EntCodec.lean`) and `walRaftU : WalUnmarshal`
(their decoders), with the pure laws the WAL's results take of them:

- `walRaftU_ok : walRaftU.Ok walRaftMr` (`ReadAll`'s fold: the round trips);
- `walRaftU_snapCoh : walRaftU.SnapCoh` (`ReadAll`'s `MustUnmarshalMessage.specWalSnap`: every snapshot
  it decodes is protobuf-go's encoding of a content with valid unknown fields);
- `walRaftMr_createOk : WalMarshalCreateOk walRaftMr` (`Create`'s initial snapshot record);
- `walRaftMr_encState_lt` (`walAreaOk`'s bound on the hard state's encoding, ledger 2026-11-14).

These laws are pure and hold of the definitions. The hard state's bytes `hsEnc` are tied to protobuf-go
by the registered `raftpb.HardState`'s trusted fact `hsEncC_ok` (wal-item3, 2026-11-21, `PbHardState.lean`),
over which `WalPbIn.MarshalHsLaw` is proved (`LawsHsMarshal.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.Codec
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.EntCodec
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.ReadAllCallees

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open go_etcd_io.raft.v3 WalEnc

section marshal
variable [GooseExts]

/-- (R3-38) `snapDropMagic = "\xffwal-snapdrop\x00"` (wal.go:994 at the fork's `fc5c79be4`). -/
def snapDropMagic : List w8 :=
  [0xff, 0x77, 0x61, 0x6c, 0x2d, 0x73, 0x6e, 0x61, 0x70, 0x64, 0x72, 0x6f, 0x70, 0x00].map (fun n : Nat => W8 n)

/-- **The raftpb instance's marshaller** (see the file header). -/
def walRaftMr : WalMarshal where
  encEntry := walEncEnt
  encState h := hsEnc (walHsCanon h)
  encSnap m al := snapEnc (walSnapCanon m al)
  snap0 := snapEnc snapC0
  encDrop h := snapDropMagic ++ hsEnc (walHsCanon h)

/-- **The raftpb instance's unmarshaller** (see the file header). -/
def walRaftU : WalUnmarshal where
  decEntry := walDecEnt
  decState := walDecHs
  decSnap := walDecSnap

/-- **The round trips** (`WalUnmarshal.Ok`). -/
theorem walRaftU_ok : walRaftU.Ok walRaftMr where
  entry e := walDecEnt_enc e
  state h := walDecHs_enc h
  snap m al := walDecSnap_enc m al
  snap0 := by
    have := walDecSnap_enc snapC0.model true
    rw [walSnapCanon_snapC0] at this
    exact this

/-- **The snapshot decoder is coherent with protobuf-go** (`WalUnmarshal.SnapCoh`). -/
theorem walRaftU_snapCoh : walRaftU.SnapCoh := by
  intro bs s hs
  change walDecSnap bs = some s at hs
  unfold walDecSnap at hs
  split at hs
  · rename_i h
    refine ⟨walSnapCanon (Classical.choose h) (Classical.choose (Classical.choose_spec h)),
      walSnapCanon_levels _ _, Classical.choose_spec (Classical.choose_spec h), ?_⟩
    rw [walSnapCanon_model]
    exact Option.some.inj hs
  · cases hs

/-- **`Create`'s marshaller premise** (`WalMarshalCreateOk`). -/
theorem walRaftMr_createOk : WalMarshalCreateOk walRaftMr :=
  ⟨rfl, by simp only [walRaftMr, walSnapCanon_snapC0]⟩

/-- **The hard state's encoding is short** (`walAreaOk`'s last conjunct). -/
theorem walRaftMr_encState_lt (hs : HardStateM) : (walRaftMr.encState hs).length < 2 ^ 32 := by
  have := walHsCanon_enc_len hs
  simp only [walRaftMr]
  omega

end marshal

end EtcdGrove
end Perennial
