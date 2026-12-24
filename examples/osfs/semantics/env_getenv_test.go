//go:build linux

package semantics

// The measurement behind env_getenv.go: os.Getenv and syscall.Getenv against
// OsState.env's docstring, over crafted envps (syscall.ForkExec re-executes the
// test binary, which passes envp as given), read back from /proc/self/environ.
// Ported from Perennial's goose/model/runtime/env_test.go. No file is used, so
// run-models-on-stock-ext4.sh's mount plays no part; it runs these with the others on the stock-ext4 configuration.

import (
	"bufio"
	"bytes"
	"encoding/hex"
	"flag"
	"math/rand"
	"os"
	"strconv"
	"strings"
	"syscall"
	"testing"
)

const envChildMarker = "semantics-env-child"

// osStateEnv is OsState.env for the environment envp, as its docstring (GooseLang/Ext/Fs/Impl.lean) defines it.
func osStateEnv(envp []string, key string) string {
	if key == "" || strings.Contains(key, "=") {
		return ""
	}
	for _, s := range envp {
		if i := strings.IndexByte(s, '='); i >= 0 && s[:i] == key {
			return s[i+1:]
		}
	}
	return ""
}

func procEnviron() ([]string, error) {
	b, err := os.ReadFile("/proc/self/environ")
	if err != nil {
		return nil, err
	}
	var envp []string
	for _, e := range bytes.Split(b, []byte{0}) {
		envp = append(envp, string(e))
	}
	// the file ends with a NUL: drop the empty field after it
	if len(envp) > 0 && envp[len(envp)-1] == "" {
		envp = envp[:len(envp)-1]
	}
	return envp, nil
}

// envSay writes a line to the parent.
func envSay(line string) {
	os.Stdout.WriteString(line + "\n")
}

// TestGetenvChild is the child: it does nothing unless launched by runEnvChild.
func TestGetenvChild(t *testing.T) {
	args := flag.Args()
	if len(args) == 0 || args[0] != envChildMarker {
		t.Skip("run by TestGetenv")
	}
	envp, err := procEnviron()
	if err != nil {
		envSay("error " + err.Error())
		return
	}
	for _, a := range args[1:] {
		kb, err := hex.DecodeString(a)
		if err != nil {
			envSay("error " + err.Error())
			return
		}
		key := string(kb)
		want := osStateEnv(envp, key)
		for range 2 {
			v := os.Getenv(key)
			sv, found := syscall.Getenv(key)
			q := strconv.Quote
			switch {
			case v != want:
				envSay("mismatch os.Getenv(" + q(key) + ") = " + q(v) + ", want " + q(want))
			case sv != want:
				envSay("mismatch syscall.Getenv(" + q(key) + ") = " + q(sv) + ", want " + q(want))
			case want != "" && !found:
				envSay("mismatch syscall.Getenv(" + q(key) + "): found false for " + q(want))
			default:
				envSay("ok " + hex.EncodeToString(kb))
			}
		}
	}
}

// runEnvChild runs TestGetenvChild with the environment envp, querying keys; it returns the
// child's lines.
func runEnvChild(t *testing.T, envp []string, keys []string) []string {
	t.Helper()
	bin, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	argv := []string{bin, "-test.run=^TestGetenvChild$", "--", envChildMarker}
	for _, k := range keys {
		argv = append(argv, hex.EncodeToString([]byte(k)))
	}
	return forkEnv(t, bin, argv, envp)
}

// forkEnv runs argv with the environment envp, passed to execve as it is; it returns the lines the
// child writes to its standard output.
func forkEnv(t *testing.T, bin string, argv, envp []string) []string {
	t.Helper()
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	pid, err := syscall.ForkExec(bin, argv, &syscall.ProcAttr{
		Env:   envp,
		Files: []uintptr{0, w.Fd(), 2},
	})
	w.Close()
	if err != nil {
		r.Close()
		t.Fatal(err)
	}
	var lines []string
	sc := bufio.NewScanner(r)
	for sc.Scan() {
		lines = append(lines, sc.Text())
	}
	r.Close()
	var ws syscall.WaitStatus
	if _, err := syscall.Wait4(pid, &ws, 0, nil); err != nil {
		t.Fatal(err)
	}
	if !ws.Exited() || ws.ExitStatus() != 0 {
		t.Fatalf("child: %v, output %q", ws, lines)
	}
	return lines
}

func checkEnv(t *testing.T, envp []string, keys []string) {
	t.Helper()
	lines := runEnvChild(t, envp, keys)
	n := 0
	for _, l := range lines {
		switch {
		case strings.HasPrefix(l, "ok "):
			n++
		case strings.HasPrefix(l, "mismatch ") || strings.HasPrefix(l, "error "):
			t.Errorf("envp %q: %s", envp, l)
		}
	}
	if n != 2*len(keys) {
		t.Errorf("envp %q: %d of %d reads checked; output %q", envp, n, 2*len(keys), lines)
	}
}

func TestGetenv(t *testing.T) {
	envp := []string{
		"ZZA=first", "ZZA=second", // duplicate: the first wins
		"ZZE=",            // set to empty
		"ZZEQ=a=b=c",      // a value containing '='
		"ZZNOEQ",          // an entry without '='
		"ZZK2", "ZZK2=v2", // an entry without '=', then the key's entry
		"",              // an empty entry
		"=ZZEMPTYKEY",   // an entry whose key is empty
		"ZZK=X=v",       // the key "ZZK", whose value starts with "X="
		"ZZB=b", "ZZB=", // duplicate, the second empty
		"ZZC=", "ZZC=c", // duplicate, the first empty
	}
	keys := []string{
		"ZZA", "ZZE", "ZZEQ", "ZZNOEQ", "ZZUNSET", "", "ZZK", "ZZK=X", "ZZEQ=a", "ZZB", "ZZC",
		"=ZZEMPTYKEY", "zza", "ZZK2",
	}
	checkEnv(t, envp, keys)
}

func TestGetenvRandom(t *testing.T) {
	rnd := rand.New(rand.NewSource(1))
	parts := []string{"ZZ", "A", "B", "=", ""}
	word := func(n int) string {
		var b strings.Builder
		for range rnd.Intn(n + 1) {
			b.WriteString(parts[rnd.Intn(len(parts))])
		}
		return b.String()
	}
	for range 100 {
		var envp []string
		for range rnd.Intn(8) {
			e := "ZZ" + word(3)
			if rnd.Intn(4) != 0 {
				e += "=" + word(3)
			}
			envp = append(envp, e)
		}
		keys := []string{""}
		for range 6 {
			keys = append(keys, "ZZ"+word(3))
		}
		for _, e := range envp {
			if i := strings.IndexByte(e, '='); i >= 0 {
				keys = append(keys, e[:i])
			}
		}
		checkEnv(t, envp, keys)
	}
}
