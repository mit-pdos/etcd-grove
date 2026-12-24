//go:build linux

package semantics

// The measurement behind env_environ.go: os.Environ and syscall.Environ against
// the rule its header states, and against os.Getenv, over crafted envps
// (syscall.ForkExec re-executes the test binary, which passes envp as given),
// read back from /proc/self/environ. No file is used, as in env_getenv_test.go.

import (
	"flag"
	"math/rand"
	"os"
	"slices"
	"strconv"
	"strings"
	"syscall"
	"testing"
)

const environChildMarker = "semantics-environ-child"

// envList is Proof/syscall/EnvList.lean's envList: what Environ returns for the environment envp.
func envList(envp []string) []string {
	var l []string
	for i, e := range envp {
		if e == "" {
			continue
		}
		key, _, hasKey := strings.Cut(e, "=")
		dup := hasKey && slices.ContainsFunc(envp[:i], func(e2 string) bool {
			key2, _, hasKey2 := strings.Cut(e2, "=")
			return hasKey2 && key2 == key
		})
		if !dup {
			l = append(l, e)
		}
	}
	return l
}

// TestEnvironChild is the child: it does nothing unless launched by checkEnviron. Its arguments
// after the marker are the envp it was given, quoted.
func TestEnvironChild(t *testing.T) {
	args := flag.Args()
	if len(args) == 0 || args[0] != environChildMarker {
		t.Skip("run by TestEnviron")
	}
	envp, err := procEnviron()
	if err != nil {
		envSay("error " + err.Error())
		return
	}
	var given []string
	for _, a := range args[1:] {
		s, err := strconv.Unquote(a)
		if err != nil {
			envSay("error " + err.Error())
			return
		}
		given = append(given, s)
	}
	if !slices.Equal(envp, given) {
		envSay("error /proc/self/environ is not the envp given")
		return
	}
	want := envList(envp)
	for _, f := range []struct {
		name string
		call func() []string
	}{{"os.Environ", os.Environ}, {"syscall.Environ", syscall.Environ}, {"os.Environ", os.Environ}, {"syscall.Environ", syscall.Environ}} {
		got := f.call()
		if got == nil || !slices.Equal(got, want) {
			envSay("mismatch " + f.name + "() = " + strconv.Quote(strings.Join(got, "\x00")) + ", want " +
				strconv.Quote(strings.Join(want, "\x00")))
			continue
		}
		for _, e := range got {
			if k, v, ok := strings.Cut(e, "="); ok && k != "" && os.Getenv(k) != v {
				envSay("mismatch os.Getenv(" + strconv.Quote(k) + "), listed as " + strconv.Quote(e))
			}
		}
		// the slice is the caller's: a later call does not see this
		for i := range got {
			got[i] = "ZZOVERWRITTEN=1"
		}
		envSay("ok")
	}
	EnvironListsGetenv()
	envSay("done")
}

func checkEnviron(t *testing.T, envp []string) {
	t.Helper()
	bin, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	argv := []string{bin, "-test.run=^TestEnvironChild$", "--", environChildMarker}
	for _, e := range envp {
		argv = append(argv, strconv.Quote(e))
	}
	lines := forkEnv(t, bin, argv, envp)
	n, done := 0, false
	for _, l := range lines {
		switch {
		case l == "ok":
			n++
		case l == "done":
			done = true
		case strings.HasPrefix(l, "mismatch ") || strings.HasPrefix(l, "error "):
			t.Errorf("envp %q: %s", envp, l)
		}
	}
	if n != 4 || !done {
		t.Errorf("envp %q: %d of 4 calls checked, done %v; output %q", envp, n, done, lines)
	}
}

func TestEnviron(t *testing.T) {
	envp := []string{
		"K=first", "K=second", // duplicate: the first wins
		"ZZE=", "ZZE=e", // duplicate, the first empty
		"ZZEQ=a=b=c",       // a value containing '='
		"ZZNOEQ", "ZZNOEQ", // an entry without '=', twice: both listed
		"ZZNOEQ=v", // its text as a key: not a duplicate
		"",         // an empty entry
		"=x", "=y", // the empty key, twice: the first listed
		"", "ZZL=last", "=", // the empty key again, with an empty value
	}
	want := []string{"K=first", "ZZE=", "ZZEQ=a=b=c", "ZZNOEQ", "ZZNOEQ", "ZZNOEQ=v", "=x", "ZZL=last"}
	if got := envList(envp); !slices.Equal(got, want) {
		t.Fatalf("envList = %q, want %q", got, want)
	}
	checkEnviron(t, envp)
	checkEnviron(t, nil)
	checkEnviron(t, []string{""})
	checkEnviron(t, []string{"=x"})
	checkEnviron(t, []string{"ZZNOEQ"})
}

func TestEnvironRandom(t *testing.T) {
	rnd := rand.New(rand.NewSource(1))
	parts := []string{"ZZ", "A", "B", "=", ""}
	for range 100 {
		var envp []string
		for range rnd.Intn(10) {
			var b strings.Builder
			for range rnd.Intn(5) {
				b.WriteString(parts[rnd.Intn(len(parts))])
			}
			envp = append(envp, b.String())
		}
		checkEnviron(t, envp)
	}
}
