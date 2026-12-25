local environments = {
    definition  = "definition",
    theorem     = "theorem",
    proposition = "proposition",
    lemma       = "lemma",
    corollary   = "corollary",
    remark      = "remark",
    example     = "example",
    conjecture  = "conjecture"
}

function Div(el)
    local env = nil

    for class, environment in pairs(environments) do
        if el.classes:includes(class) then
            env = environment
            break
        end
    end

    if not env then
        return nil
    end

    local name = el.attributes["name"] or ""
    local result = {
        pandoc.RawBlock(
            "latex",
            "\\begin{" .. env .. "}" ..
            (name ~= "" and "[" .. name .. "]" or "") ..
            (el.identifier ~= "" and "\\label{" .. el.identifier .. "}" or "")
        )
    }

    for _, block in ipairs(el.content) do
        table.insert(result, block)
    end

    table.insert(
        result,
        pandoc.RawBlock("latex", "\\par\\hfill$\\lrcorner$")
    )

    table.insert(
        result,
        pandoc.RawBlock("latex", "\\end{" .. env .. "}")
    )

    return result
end
