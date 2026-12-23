// Package unmarshaluserfresh checks what proto.UnmarshalUser's post says of a decoded user's Options
// message (auth.ownUserX, Proof/go_etcd_io/etcd/server/v3/auth/Buckets.lean): a fresh message, its
// hidden cells (state, sizeCache) reachable by nobody else, which only protobuf's runtime writes
// afterwards. Run with -race: TestConcurrentRuntimeUse is a claim about data races.
package unmarshaluserfresh

import (
	"bytes"
	"reflect"
	"sync"
	"sync/atomic"
	"testing"
	"unsafe"

	"go.etcd.io/etcd/api/v3/authpb"
	"google.golang.org/protobuf/proto"
)

func cell(m any, name string) unsafe.Pointer {
	return unsafe.Pointer(reflect.ValueOf(m).Elem().FieldByName(name).UnsafeAddr())
}

func sizeCache(m any) int32 { return atomic.LoadInt32((*int32)(cell(m, "sizeCache"))) }

func messageInfo(m any) unsafe.Pointer {
	f := reflect.ValueOf(m).Elem().FieldByName("state").FieldByName("atomicMessageInfo")
	return atomic.LoadPointer((*unsafe.Pointer)(unsafe.Pointer(f.UnsafeAddr())))
}

// valid wire format, no known field of UserAddOptions
var unknown = []byte{0x10, 0x05, 0x3a, 0x02, 'x', 'y'}

func user(noPassword bool, uf []byte) *authpb.User {
	o := &authpb.UserAddOptions{NoPassword: noPassword}
	o.ProtoReflect().SetUnknown(uf)
	return &authpb.User{Name: []byte("u"), Password: []byte("p"), Roles: []string{"r"}, Options: o}
}

func encode(t *testing.T, u *authpb.User) []byte {
	t.Helper()
	b, err := proto.Marshal(u)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func decode(t *testing.T, b []byte, u *authpb.User) {
	t.Helper()
	if err := proto.Unmarshal(b, u); err != nil {
		t.Fatal(err)
	}
}

func checkZero(t *testing.T, what string, o *authpb.UserAddOptions) {
	t.Helper()
	if o == nil {
		t.Fatalf("%s: no Options", what)
	}
	if s := sizeCache(o); s != 0 {
		t.Errorf("%s: sizeCache %d after the decode, want 0", what, s)
	}
	if messageInfo(o) != nil {
		t.Errorf("%s: state set after the decode", what)
	}
}

// Both cells are zero after the decode, for every shape of Options, also when the destination was used
// before: Unmarshal resets it, and its old Options message is neither reused nor written.
func TestCellsZero(t *testing.T) {
	for _, np := range []bool{false, true} {
		for _, uf := range [][]byte{nil, unknown} {
			b := encode(t, user(np, uf))
			var u authpb.User
			decode(t, b, &u)
			checkZero(t, "fresh destination", u.Options)
			if u.Options.NoPassword != np || !bytes.Equal(u.Options.ProtoReflect().GetUnknown(), uf) {
				t.Errorf("decoded %v", &u)
			}

			old := user(!np, nil)
			encode(t, old)
			oldOpts, oldSize, oldInfo := old.Options, sizeCache(old.Options), messageInfo(old.Options)
			if oldSize == 0 || oldInfo == nil {
				t.Fatal("control: the old Options' cells are not set")
			}
			decode(t, b, old)
			checkZero(t, "used destination", old.Options)
			if old.Options == oldOpts {
				t.Error("the destination's old Options message was reused")
			}
			if sizeCache(oldOpts) != oldSize || messageInfo(oldOpts) != oldInfo || oldOpts.NoPassword != !np {
				t.Error("the decode wrote the destination's old Options message")
			}
		}
	}
}

// Two decodes of the same bytes give distinct messages, sharing neither with each other nor with the input.
func TestNotShared(t *testing.T) {
	b := encode(t, user(true, unknown))
	var u, v authpb.User
	decode(t, b, &u)
	decode(t, b, &v)
	if u.Options == v.Options {
		t.Fatal("two decoded users share one Options message")
	}
	encode(t, &u)
	if sizeCache(u.Options) == 0 {
		t.Fatal("control: Marshal did not set the size cache")
	}
	checkZero(t, "the other user", v.Options)

	for i := range b {
		b[i] = 0xff
	}
	for _, w := range []*authpb.User{&u, &v} {
		if !w.Options.NoPassword || !bytes.Equal(w.Options.ProtoReflect().GetUnknown(), unknown) {
			t.Error("overwriting the input changed a decoded Options")
		}
	}
}

// The runtime's own uses, together, of users sharing one decoded Options message, as etcd's
// UserChangePassword shares it: under -race no report, the bytes right each time, and at the end the cells
// hold what the runtime stores (size+1; the type's one message info).
func TestConcurrentRuntimeUse(t *testing.T) {
	want := encode(t, user(true, unknown))
	for round := 0; round < 50; round++ {
		var u authpb.User
		decode(t, want, &u)
		checkZero(t, "before", u.Options)
		var wg sync.WaitGroup
		for i := 0; i < 8; i++ {
			w := &authpb.User{Name: u.Name, Password: u.Password, Roles: u.Roles, Options: u.Options}
			wg.Add(1)
			go func() {
				defer wg.Done()
				switch i % 4 {
				case 0, 1:
					if b, err := proto.Marshal(w); err != nil || !bytes.Equal(b, want) {
						t.Errorf("Marshal: %x, %v", b, err)
					}
				case 2:
					if n := proto.Size(w); n != len(want) {
						t.Errorf("Size %d, want %d", n, len(want))
					}
				case 3:
					_ = w.String()
				}
			}()
		}
		wg.Wait()
		if got, want := int(sizeCache(u.Options)), proto.Size(u.Options)+1; got != want {
			t.Fatalf("sizeCache %d, want %d", got, want)
		}
		if messageInfo(u.Options) != messageInfo(user(false, unknown).Options) {
			t.Fatal("state is not the type's message info")
		}
	}
}

// Many decodes of one input, some concurrent, every user kept alive: all Options messages are distinct,
// none is the encoded user's, and all their cells are zero until the runtime uses one, which leaves the
// others' zero.
func TestManyDecodes(t *testing.T) {
	const workers, each = 8, 500
	src := user(true, unknown)
	b := encode(t, src)
	users := make([]*authpb.User, workers*each)
	var wg sync.WaitGroup
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < each; i++ {
				u := new(authpb.User)
				if err := proto.Unmarshal(b, u); err != nil {
					t.Error(err)
					return
				}
				users[w*each+i] = u
			}
		}()
	}
	wg.Wait()
	if t.Failed() {
		t.FailNow()
	}
	seen := map[*authpb.UserAddOptions]bool{src.Options: true}
	for i, u := range users {
		if seen[u.Options] {
			t.Fatalf("decode %d shares its Options message", i)
		}
		seen[u.Options] = true
		checkZero(t, "a decode", u.Options)
	}
	for i := 0; i < len(users); i += 2 {
		if got := encode(t, users[i]); !bytes.Equal(got, b) {
			t.Fatalf("decode %d encodes to %x", i, got)
		}
	}
	for i := 1; i < len(users); i += 2 {
		checkZero(t, "a decode not marshalled", users[i].Options)
	}
}
