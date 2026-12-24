package t

import (
	"bytes"
	"encoding/json"
	"reflect"
	"testing"
	"time"
)

func TestTime(t *testing.T) {
	const good = `"2001-02-03T04:05:06Z"`
	values := []string{
		good, `"2001-02-03T04:05:06\u005a"`, `"2001-02-03\u005404:05:06Z"`,
		`"2001-02-03T04:05:06.123456789Z"`, `"2001-02-03T04:05:06.1234567891Z"`,
		`"2001-02-03T04:05:06,4Z"`, `"2001-02-03T04:05:06.001-07:30"`,
		`"2001-02-03T04:05:06+05:30"`, `"2001-02-03T04:05:06+25:00"`,
		`"0000-01-01T00:00:00Z"`, `"9999-12-31T23:59:59Z"`,
		`"-0001-01-01T00:00:00Z"`, `"10000-01-01T00:00:00Z"`,
		`"bad"`, `"\ud800"`, `null`, `12`, `{}`, `[]`,
	}
	for _, value := range values {
		for _, prefix := range []string{`{"OK":true,`, `{"Now":` + good + `,`} {
			// An escaped Z must parse. A bad second Now must preserve
			// the first, and a later field must still be processed.
			input := prefix + `"Now":` + value + `,"ok":true}`
			data := []byte(input)
			var want, got Health
			wantErr := json.Unmarshal([]byte(input), &want)
			gotErr := (*Health)(nil).JSONModelUnmarshal(data, &got)
			if !bytes.Equal(data, []byte(input)) || (wantErr == nil) != (gotErr == nil) ||
				!reflect.DeepEqual(want, got) {
				t.Errorf("%s real %+v (%v), codec %+v (%v)", input, want, wantErr, got, gotErr)
			}
		}
	}
	for _, year := range []int{-1, 0, 9999, 10000} {
		v := Health{Now: time.Date(year, 1, 1, 0, 0, 0, 0, time.UTC)}
		want, wantErr := json.Marshal(v)
		got, gotErr := v.JSONModelMarshal(v)
		if (wantErr == nil) != (gotErr == nil) || (wantErr == nil && !bytes.Equal(want, got)) {
			t.Errorf("year %d real %s (%v), codec %s (%v)", year, want, wantErr, got, gotErr)
		}
	}
}
