// Package unmarshaluser: the Go check of proto.UnmarshalUser.spec's UTF-8 premise
// (Spec/google_golang_org/protobuf/proto/UnmarshalUser.lean; found false without it by the axiom
// review notes/axiom-review/newauthstore-1c-a.md, fixed 2026-12-05, notes/specs-only/ledger.md).
//
// authpb.User's roles are a proto3 `repeated string` (api/v3/authpb/auth.proto: `repeated string
// roles = 3`), which protobuf-go v1.36.12 (the version examples/go.mod selects) validates on decode
// (internal/impl/codec_gen.go, consumeStringSliceValidateUTF8: errInvalidUTF8). So no bytes decode
// to a user with a non-UTF-8 role: proto.Unmarshal of such wire bytes returns an error, never nil,
// which is why the spec quantifies only over records whose roles are all valid UTF-8 (as
// proto.MarshalUser.spec does). The same bytes with a valid role decode fine (the control).
package unmarshaluser

import (
	"testing"

	"go.etcd.io/etcd/api/v3/authpb"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

// userWire hand-builds the wire bytes of a User{Name: name, Roles: roles} (fields 1 and 3, length
// delimited), so that a role need not be valid UTF-8 (proto.Marshal refuses to produce one).
func userWire(name []byte, roles ...string) []byte {
	var b []byte
	b = protowire.AppendTag(b, 1, protowire.BytesType)
	b = protowire.AppendBytes(b, name)
	for _, r := range roles {
		b = protowire.AppendTag(b, 3, protowire.BytesType)
		b = protowire.AppendString(b, r)
	}
	return b
}

// The attack: a role that is not valid UTF-8 makes Unmarshal fail (non-nil error).
func TestInvalidUTF8RoleRefused(t *testing.T) {
	for _, bad := range []string{"\xff", "ok\x80", "\xc3"} {
		var u authpb.User
		err := proto.Unmarshal(userWire([]byte("a"), "r0", bad), &u)
		if err == nil {
			t.Fatalf("Unmarshal accepted the non-UTF-8 role %q: %v", bad, u.Roles)
		}
		t.Logf("role %q: error: %v", bad, err)
	}
}

// The control: the same bytes with a valid role decode, to the record they encode.
func TestValidRoleDecodes(t *testing.T) {
	var u authpb.User
	if err := proto.Unmarshal(userWire([]byte("a"), "r0", "ok"), &u); err != nil {
		t.Fatalf("Unmarshal refused valid bytes: %v", err)
	}
	if string(u.Name) != "a" || len(u.Roles) != 2 || u.Roles[0] != "r0" || u.Roles[1] != "ok" {
		t.Fatalf("decoded %v", &u)
	}
	// and they are what proto.Marshal writes for that record
	b, err := proto.Marshal(&authpb.User{Name: []byte("a"), Roles: []string{"r0", "ok"}})
	if err != nil || string(b) != string(userWire([]byte("a"), "r0", "ok")) {
		t.Fatalf("Marshal: %x, %v", b, err)
	}
}
