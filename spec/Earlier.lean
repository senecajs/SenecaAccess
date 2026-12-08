import SenecaAccess.Coverage.Ecommerce
import SenecaAccess.Coverage.Saas
import SenecaAccess.Coverage.Slack
import SenecaAccess.Coverage.GitHub
import SenecaAccess.Coverage.Cloudflare

/-!
# The coverage analyses on the earlier entity check

The five coverage analyses were written before a key said which source it
reads (see the module `SenecaAccess.Key`). Until each is redone on the
entity check as it now is, it is built from this root, on the check as it
was: `SenecaAccess.Earlier.Entity`, and what the analyses shared in
`SenecaAccess.Earlier.Basic`.

Those two modules give the names `gather`, `Policy.AllowsEntity` and
`Policy.AllowsOperation`, among others, to what `SenecaAccess.Entity` now
defines differently. So no module imports both, and these have a root of
their own. An analysis that is redone imports `SenecaAccess.Coverage.Basic`
and moves to the root `SenecaAccess`. When the last has moved, this root
and the two modules go.
-/
