"""Check the fixed reader's public Core imports at its source and resolved dependency gates."""
from pathlib import Path
from tempfile import TemporaryDirectory

from engine.reader import trust


def main() -> None:
    with TemporaryDirectory() as temp:
        local = Path(temp) / "build"
        prefix = Path(temp) / "toolchain"
        public = {"ArtaEngine.GeneratedName", "ArtaEngine.InputLimits", "ArtaEngine.Core.Types", "ArtaEngine.Core.Term",
                  "ArtaEngine.Core.Source"}
        restricted = {"ArtaEngine.Core.Adapter", "ArtaEngine.Core.Arena", "ArtaEngine.Core.Codec",
                      "ArtaEngine.Core.Extension"}
        for module in trust.MODULES:
            allowed = trust.allowed_dependencies(module, prefix, local)
            for target in sorted(public | restricted):
                expected = target in public or (target == "ArtaEngine.Core.Arena" and module == "ArtaReader.Stream")
                try:
                    trust.check_source(module, f"module\npublic import {target}\n")
                except ValueError as error:
                    if expected or "unapproved import" not in str(error):
                        raise
                else:
                    if not expected:
                        raise ValueError(f"{module} admitted {target}")
                artifact = local.joinpath(*target.split(".")).with_suffix(".olean")
                if (artifact in allowed) != expected:
                    raise ValueError(f"resolved dependency gate disagrees for {module} importing {target}")
    print("A7 reader import controls passed", flush=True)


if __name__ == "__main__":
    main()
